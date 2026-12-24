import OMAReductions.R_mo_262380_R1_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic

-- Step mo-262380.R1.H1.R1.H1.R1.H4
-- Reuses MockThetaEndpoint pentagonal/cyclotomic-filter machinery from proofs/mo-262380.R1.H1.R1.H2.lean
-- and proves the translated pentagonal support window bound H4 via the last_row cancellation identity.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4d6121853957c492d71dd86610cd0fec9cba377c/proofs/mo-262380.R1.H1.R1.H2.lean (via LTS Wiki)

namespace MockThetaEndpoint
open Finset

variable {R : Type*} [CommRing R]

/-- Products in an individual row. -/
def poch (q a : R) : ℕ → R
  | 0 => 1
  | n+1 => poch q a n * (1 - a * q^(n+1))

def gen (N : ℕ) (q a y : R) : R :=
  ∑ n ∈ range N, poch q a n * y^n

private theorem poch_first (q a : R) (n : ℕ) :
    poch q a (n+1) = (1-a*q)*poch q (a*q) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    change poch q a (n+1) * (1-a*q^(n+1+1)) =
      (1-a*q)*(poch q (a*q) n * (1-a*q*q^(n+1)))
    rw [ih, pow_succ q (n+1)]
    ring

private theorem remove_first (q a y : R) (N : ℕ) :
    ∑ n ∈ range N, poch q a (n+1)*y^(n+1) = y*(1-a*q)*gen N q (a*q) y := by
  unfold gen
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [poch_first, pow_succ]
  ring

private theorem shift_sum (f : ℕ → R) (N : ℕ) :
    (∑ n ∈ range N, f (n+1)) + f 0 = (∑ n ∈ range N, f n) + f N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ f]; linear_combination ih

theorem gen_first {N : ℕ} {q a y : R} (hz : poch q a N = 0) :
    gen N q a y = 1+y*(1-a*q)*gen N q (a*q) y := by
  have h := shift_sum (fun n => poch q a n*y^n) N
  rw [remove_first, hz] at h
  simpa [gen, poch, add_comm] using h.symm

theorem gen_difference {N : ℕ} {q a y : R} (hz : poch q a N = 0) :
    (1-y)*gen N q a y = 1-a*q*y*gen N q a (q*y) := by
  have h := shift_sum (fun n => poch q a n*y^n) N
  have hsum : (∑ n ∈ range N, poch q a (n+1)*y^(n+1)) =
      y*gen N q a y - a*q*y*gen N q a (q*y) := by
    simp only [gen, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    simp only [poch, pow_succ, mul_pow]
    ring
  rw [hsum, hz] at h
  simp only [poch, pow_zero, one_mul, zero_mul, add_zero] at h
  change (1-y)*(∑ n ∈ range N, poch q a n*y^n) = _
  unfold gen at h ⊢
  linear_combination -h

def theta (N : ℕ) (q x : R) := (1-x)*gen N q x x

theorem theta_step {N : ℕ} {q x : R} (hz : poch q x N = 0) :
    theta N q x = 1-q*x^2-q^2*x^3*theta N q (q*x) := by
  rw [theta, gen_difference hz, gen_first (y := q*x) hz]
  unfold theta
  rw [mul_comm x q]
  ring


/-- The polynomial basis used by the finite root-of-unity duality. -/
def basis (z y : R) : ℕ → R
  | 0 => 1
  | n+1 => basis z y n * (y-z^(n+1))

def dual (N : ℕ) (z y : R) := ∑ n ∈ range N, basis z y n

private theorem basis_shift (z y : R) (n : ℕ) :
    basis z (z*y) (n+1) = (y-1) * z^(n+1) * basis z y n := by
  induction n with
  | zero => simp [basis]; ring
  | succ n ih =>
    change basis z (z*y) (n+1) * (z*y-z^(n+1+1)) =
      (y-1)*z^(n+1+1)*(basis z y n*(y-z^(n+1)))
    rw [ih, pow_succ z (n+1)]
    ring

theorem dual_difference (z y : R) (n : ℕ) :
    dual (n+1) z (z*y) = (y-1)^2*dual (n+1) z y + y-y*(y-1)*basis z y n := by
  have h : (∑ j ∈ range n, basis z (z*y) (j+1)) =
      (y-1)*(y * dual n z y - (∑ j ∈ range n, basis z y (j+1))) := by
    simp only [dual, mul_sum, ← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [basis_shift, basis]
    ring
  have htel := shift_sum (basis z y) n
  rw [show basis z y 0 = 1 from rfl] at htel
  unfold dual at h ⊢
  rw [Finset.sum_range_succ' (basis z (z*y)), h, Finset.sum_range_succ]
  change _ + 1 = _
  linear_combination (1-y)*htel

private theorem basis_eq_zero_at {n j : ℕ} (z : R) (hj : 0 < j) (hjn : j ≤ n) :
    basis z (z^j) n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hjn with h | h
    · simp [h, basis]
    · simp [basis, ih (by omega)]

theorem dual_at_power {q z : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1)
    (hqz : z*q=1) (i : ℕ) (hi : i < u) :
    dual u z (q^i) = q^(i+1) + (1-q^(i+1))^2 * dual u z (q^(i+1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  have hzq : z*q^(i+1)=q^i := by rw [pow_succ']; calc
    z*(q*q^i) = (z*q)*q^i := by ring
    _ = _ := by rw [hqz, one_mul]
  have hv : q^(i+1)=z^(n-i) := by
    calc
      q^(i+1) = (z*q)^(n-i)*q^(i+1) := by simp [hqz]
      _ = z^(n-i)*q^(n-i+(i+1)) := by rw [mul_pow,pow_add]; ring
      _ = _ := by rw [show n-i+(i+1)=n+1 by omega,hq,mul_one]
  have h := dual_difference z (q^(i+1)) n
  rw [hzq] at h
  by_cases he : n = i
  · subst i; simpa [hq] using h
  · have hzero : basis z (q^(i+1)) n = 0 := by
      rw [hv]; exact basis_eq_zero_at z (by omega) (by omega)
    rw [hzero] at h
    linear_combination h

private theorem iterated_dual (q : R) (f : ℕ → R) (k : ℕ)
    (hf : ∀ j < k, f j = q^(j+1)+(1-q^(j+1))^2*f (j+1)) :
    f 0 = (∑ j ∈ range k, q^(j+1)*(poch q 1 j)^2) + (poch q 1 k)^2 * f k := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    have h := ih (fun j hj => hf j (by omega))
    rw [hf k (by omega)] at h
    rw [Finset.sum_range_succ, poch, one_mul]
    linear_combination h

theorem duality {q z : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1) (hqz : z*q=1) :
    dual u z 1 = ∑ j ∈ range u, q^(j+1)*(poch q 1 j)^2 := by
  have h := iterated_dual q (fun i => dual u z (q^i)) u (dual_at_power hu hq hqz)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  simpa [poch, hq] using h

/-- The triangular exponent in the finite pentagonal expansion. -/
def pent (a : ℕ) := a*(3*a+1)/2

private theorem pent_add (a : ℕ) : pent (a+1) = pent a + 3*a+2 := by
  unfold pent
  have h : (a+1)*(3*(a+1)+1) = a*(3*a+1) + 2*(3*a+2) := by ring
  rw [h]
  omega

/-- Finite iteration before specializing the root or the coefficient ring. -/
theorem theta_iterate (q x : R) (N k : ℕ)
    (hz : ∀ j < k, poch q (q^j*x) N = 0) :
    theta N q x =
      (∑ a ∈ range k, (-1:R)^a*x^(3*a)*q^(pent a)*(1-q^(2*a+1)*x^2))
      + (-1:R)^k*x^(3*k)*q^(pent k)*theta N q (q^k*x) := by
  induction k with
  | zero => simp [pent]
  | succ k ih =>
    have h := ih (fun j hj => hz j (by omega))
    have eqn := theta_step (hz k (by omega))
    rw [eqn] at h
    rw [Finset.sum_range_succ, pent_add]
    rw [show 3*(k+1) = 3*k+3 by omega, pow_add x,
      show pent k + 3*k + 2 = pent k + (3*k+2) by omega, pow_add q]
    rw [pow_succ (-1:R), pow_succ q k]
    have hq : q * (q^k*x) = (q^k*q)*x := by ring
    rw [hq] at h
    rw [h]
    simp only [mul_pow, ← pow_mul]
    rw [show k*2=2*k by omega,show k*3=3*k by omega]
    simp only [pow_add]
    ring

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset
variable {R : Type*} [CommRing R]

theorem poch_blocks (q a : R) (n m : ℕ) :
    poch q a (n+m) = poch q a n * poch q (a*q^n) m := by
  induction m with
  | zero => simp [poch]
  | succ m ih =>
    change poch q a (n+m) * (1-a*q^(n+m+1)) =
      poch q a n * (poch q (a*q^n) m * (1-(a*q^n)*q^(m+1)))
    rw [ih,show n+m+1=n+(m+1) by omega, pow_add]
    ring

theorem poch_factor {l n : ℕ} (hl : 0 < l) (hn : l ≤ n) (q a : R) :
    1-a*q^l ∣ poch q a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [poch]
    rcases Nat.eq_or_lt_of_le hn with h | h
    · rw [h]; exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (by omega)) _

theorem poch_zero_three_blocks {u : ℕ} (q e : R) (hq : q^u=1) (he : e^3=0)
    (j : ℕ) (hj : j < u) : poch q (q^j*(1+e)) (3*u) = 0 := by
  have hd := poch_factor (l := u-j) (n := u) (by omega) (by omega) q (q^j*(1+e))
  have hz : 1-(q^j*(1+e))*q^(u-j) = -e := by
    have hh : q^j * q^(u-j) = 1 := by rw [← pow_add,show j+(u-j)=u by omega,hq]
    calc
      _ = 1-(q^j*q^(u-j))*(1+e) := by ring
      _ = -e := by rw [hh]; ring
  rw [hz] at hd
  obtain ⟨b,hb⟩ := hd
  rw [show 3*u=u+(u+u) by omega, poch_blocks, hq, mul_one,
    poch_blocks q _ u u, hq, mul_one, hb]
  linear_combination -b^3*he

theorem power_two_terms (e : R) (he : e^3=0) (n : ℕ) :
    (1+e)^n = 1+(n:R)*e+(n.choose 2:R)*e^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih]
    simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    linear_combination (n.choose 2:R)*he

private theorem vanish_gen_tail {q : R} {u n : ℕ} (hu : 0 < u) (hq : q^u=1)
    (hn : u ≤ n) : poch q 1 n = 0 := by
  have h := poch_factor (l := u) (n := n) hu hn q 1
  simpa [hq] using h

theorem stable_gen {q : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1) :
    gen (3*u) q 1 1 = gen u q 1 1 := by
  simp only [gen,one_pow,mul_one]
  rw [show 3*u = u + (2*u) by omega, sum_range_add]
  have h : (∑ j ∈ range (2*u), poch q 1 (u+j))=0 :=
    sum_eq_zero (fun j _ => vanish_gen_tail hu hq (by omega))
  rw [h,add_zero]

private theorem sq_poch (q e : R) (he : e^3=0) (n : ℕ) :
    e^2 * poch q (1+e) n = e^2 * poch q 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [poch, one_mul]
    linear_combination (1-q^(n+1))*ih - (poch q (1+e) n * q^(n+1))*he

private theorem sq_power (e : R) (he : e^3=0) (n : ℕ) :
    e^2*(1+e)^n = e^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linear_combination (1+e)*ih + he

theorem sq_gen (q e : R) (he : e^3=0) (n : ℕ) :
    e^2 * gen n q (1+e) (1+e) = e^2 * gen n q 1 1 := by
  simp only [gen,mul_sum,one_pow,mul_one]
  apply sum_congr rfl
  intro j _
  calc
    _ = (e^2*(1+e)^j)*poch q (1+e) j := by ring
    _ = _ := by rw [sq_power e he, sq_poch q e he]

theorem odd_left {u : ℕ} {q e : R} (hu : Odd u) (hq : q^u=1) (he : e^3=0) [CharP R 2] :
    (1+(1+e)^(3*u))*theta (3*u) q (1+e) = e^2 * gen u q 1 1 := by
  obtain ⟨v,rfl⟩ := hu
  have hone : (↑(3*(2*v+1)):R)=1 := by
    push_cast
    have h2 := CharP.cast_eq_zero R 2
    norm_num at h2 ⊢
    rw [h2]
    ring_nf
    linear_combination h2
  rw [theta,power_two_terms e he,hone]
  have h := CharP.cast_eq_zero R 2
  have hneg : (-1:R)=1 := by linear_combination -h
  have h' : (1+(1+(1:R)*e+(↑((3*(2*v+1)).choose 2):R)*e^2))*(1-(1+e)) = e^2 := by
    linear_combination -(↑((3*(2*v+1)).choose 2):R)*he - (e+e^2)*h
  rw [← mul_assoc,h',sq_gen q e he,stable_gen (by omega) hq]

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset
variable {R : Type*} [CommRing R]

theorem pent_double (a : ℕ) : 2 * pent a = a*(3*a+1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h : pent (a+1) = pent a+3*a+2 := by
      unfold pent
      rw [show (a+1)*(3*(a+1)+1)=a*(3*a+1)+2*(3*a+2) by ring]
      omega
    rw [h]
    nlinarith only [ih]

private theorem power_mod {q : R} {u : ℕ} (hq : q^u=1) (n : ℕ) :
    q^(n%u) = q^n := by
  conv_rhs => rw [← Nat.mod_add_div n u, pow_add, pow_mul, hq, one_pow, mul_one]

private theorem reflected_power {u a : ℕ} {q : R} (hu : Odd u) (hq : q^u=1)
    (ha : a<u) : q^(pent (u-1-a)+2*(u-1-a)+1) = q^(pent a) := by
  obtain ⟨m,rfl⟩ := hu
  let b := 2*m+1-1-a
  have H : a+b=2*m := by dsimp [b]; omega
  have E : pent b+2*b+1+(2*m+1)*(3*a) = pent a+(2*m+1)*(3*m+1) := by
    have h₁ := pent_double a
    have h₂ := pent_double b
    zify at H h₁ h₂ ⊢
    apply (mul_right_inj' (by decide : (2:ℤ) ≠ 0)).mp
    linear_combination h₂-h₁+(3*(b:ℤ)-3*(a:ℤ)+6*(m:ℤ)+5)*H
  have Z := congrArg (fun n : ℕ => q^n) E
  simpa only [pow_add q (pent b+2*b+1),pow_add q (pent a),pow_mul q (2*m+1),
    hq,one_pow,mul_one] using Z

private theorem paired_power {u a : ℕ} {e : R} [CharP R 2] (hu : Odd u)
    (he : e^3=0) (ha : a<u) :
    (1+e)^(3*a)+(1+e)^(3*(u-1-a)+2) =
      if a%2=(u-1)/2%2 then e^2 else 0 := by
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  have h4 : (1+e)^4=1 := by
    linear_combination (e+4)*he + (2*e+3*e^2)*h2
  have hl := power_mod h4 (3*a)
  have hr := power_mod h4 (3*(u-1-a)+2)
  rw [←hl,←hr]
  obtain ⟨m,rfl⟩ := hu
  have ham : a ≤ 2*m := by omega
  have H : ((3*(2*m+1-1-a)+2)%4 + (3*a)%4)%4 = (6*(m%2)+2)%4 := by
    rw [← Nat.add_mod, show 3*(2*m+1-1-a)+2+3*a=6*m+2 by omega]
    have hh := Nat.mod_add_div m 2
    omega
  have par : (3*a)%4%2=a%2 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),Nat.mul_mod]
    simp
  by_cases A : a%2=m%2
  · rw [if_pos (by omega)]
    have hx : (3*a)%4<4 := Nat.mod_lt _ (by decide)
    interval_cases h : (3*a)%4 <;>
      first
      | rw [show (3*(2*m+1-1-a)+2)%4=2 by omega]; linear_combination h2*(1+e)
      | rw [show (3*(2*m+1-1-a)+2)%4=3 by omega]; linear_combination he+h2*(1+2*e+e^2)
      | rw [show (3*(2*m+1-1-a)+2)%4=0 by omega]; linear_combination h2*(1+e)
      | rw [show (3*(2*m+1-1-a)+2)%4=1 by omega]; linear_combination he+h2*(1+2*e+e^2)
  · have hx : (3*a)%4<4 := Nat.mod_lt _ (by decide)
    have hh : (3*(2*m+1-1-a)+2)%4=(3*a)%4 := by
      interval_cases h : (3*a)%4 <;> omega
    rw [if_neg (by omega),hh]
    linear_combination (1+e)^((3*a)%4)*h2

/-- In a ring with a cube-zero element, the recurrence detects a pentagonal sum. -/
theorem weighted_pentagonal {u : ℕ} {q e : R} [CharP R 2]
    (hu : Odd u) (hq : q^u=1) (he : e^3=0) :
    e^2 * gen u q 1 1 =
      e^2 * ∑ a ∈ range u, if a%2=(u-1)/2%2 then q^(pent a) else 0 := by
  let x := 1+e
  let T := theta (3*u) q x
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  have hm : (-1:R)=1 := by linear_combination -h2
  have hsub (c d : R) : c-d=c+d := by linear_combination -d*h2
  have hp : q^(pent u)=1 := by
    obtain ⟨m,rfl⟩ := hu
    have hp₁ := pent_double (2*m+1)
    have hp₂ : pent (2*m+1)=(2*m+1)*(3*m+2) := by nlinarith only [hp₁]
    rw [hp₂,pow_mul,hq,one_pow]
  have h := theta_iterate q x (3*u) u (poch_zero_three_blocks q e hq he)
  simp only [hm,one_pow,one_mul,hp,mul_one,hq,hsub] at h
  change T = _ + x^(3*u)*T at h
  let f := fun a : ℕ => q^(pent a)*x^(3*a)
  let g := fun a : ℕ => q^(pent a+2*a+1)*x^(3*a+2)
  have splitTerm (a : ℕ) :
      x^(3*a)*q^(pent a)*(1+q^(2*a+1)*x^2) = f a+g a := by
    simp only [f,g,pow_add]; ring
  simp_rw [splitTerm] at h
  rw [sum_add_distrib,←sum_range_reflect g u,←sum_add_distrib] at h
  have hsum : (1+x^(3*u))*T = ∑ a ∈ range u, (f a+g (u-1-a)) := by
    linear_combination h + (x^(3*u)*T)*h2
  calc
    _ = (1+x^(3*u))*T := (odd_left hu hq he).symm
    _ = _ := hsum
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      have ha' := mem_range.mp ha
      simp only [f,g,reflected_power hu hq ha',←mul_add]
      rw [show x^(3*a)+x^(3*(u-1-a)+2) = _ from paired_power hu he ha']
      split_ifs <;> ring

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset Polynomial

private theorem map_poch {K A : Type*} [CommRing K] [CommRing A] (i : K →+* A)
    (q y : K) (n : ℕ) : i (poch q y n) = poch (i q) (i y) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih => simp [poch,ih]

private theorem map_gen {K A : Type*} [CommRing K] [CommRing A] (i : K →+* A)
    (q : K) (n : ℕ) : i (gen n q 1 1) = gen n (i q) 1 1 := by
  simp [gen,map_poch]

/-- The product sum at any odd-order root in a characteristic-two commutative ring. -/
theorem pentagonal_identity {K : Type*} [CommRing K] [CharP K 2] {u : ℕ} {q : K}
    (hu : Odd u) (hq : q^u=1) :
    gen u q 1 1 = ∑ a ∈ range u, if a%2=(u-1)/2%2 then q^(pent a) else 0 := by
  classical
  let f : K[X] := X^3
  let i := AdjoinRoot.of f
  let e := AdjoinRoot.root f
  have cancel (v w : K) (H : e^2*i v=e^2*i w) : v=w := by
    have Z : AdjoinRoot.mk f (X^2*C v) = AdjoinRoot.mk f (X^2*C w) := by
      simpa only [map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] using H
    have hcoeff := (Polynomial.X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp Z)) 2 (by decide)
    apply sub_eq_zero.mp
    simpa [coeff_mul_C,coeff_X_pow] using hcoeff
  have hinj : Function.Injective i := fun v w h => cancel v w (congrArg (e^2 * ·) h)
  let : CharP (AdjoinRoot f) 2 := charP_of_injective_ringHom hinj 2
  have he : e^3=0 := by
    calc
      _ = AdjoinRoot.mk f f := by simp [f,e,map_pow]
      _ = 0 := AdjoinRoot.mk_self
  have hiq : (i q)^u=1 := by rw [←map_pow,hq,map_one]
  have h := weighted_pentagonal hu hiq he
  apply cancel
  rw [map_gen,map_sum]
  simpa only [apply_ite,map_zero,map_pow] using h

private theorem basis_one {K : Type*} [CommRing K] (z : K) (n : ℕ) :
    basis z 1 n = poch z 1 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [basis,poch,ih]

/-- The original squared product sum at a root, expressed at its inverse. -/
theorem endpoint_identity {K : Type*} [CommRing K] [CharP K 2] {u : ℕ} {q z : K}
    (hu : Odd u) (hq : q^u=1) (hzq : z*q=1) :
    (∑ j ∈ range u, q^(j+1)*(poch q 1 j)^2) =
      ∑ a ∈ range u, if a%2=(u-1)/2%2 then z^(pent a) else 0 := by
  have hu' : 0<u := by obtain ⟨m,rfl⟩ := hu; omega
  have hz : z^u=1 := by
    have h := congrArg (fun x : K => x^u) hzq
    simpa only [mul_pow,hq,mul_one,one_pow] using h
  rw [←duality hu' hq hzq,←pentagonal_identity hu hz]
  simp [dual,gen,basis_one]

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset Polynomial

/-- This is the literal product-sum in the registered binary endpoint. -/
noncomputable def sitePoly (u : ℕ) : (ZMod 2)[X] :=
  ∑ n ∈ range u, ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2

private theorem site_row {R : Type*} [CommRing R] [CharP R 2] (q : R) (n : ℕ) :
    ∏ j ∈ Icc 1 n, q*(1+q^j)^2 = q^n*(poch q 1 n)^2 := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    have step : Icc 1 (n+1) = insert (n+1) (Icc 1 n) :=
      (insert_Icc_right_eq_Icc_succ (a := 1) (b := n) (by simp)).symm
    rw [step,
      prod_insert (by simp),ih,pow_succ,poch,one_mul,CharTwo.sub_eq_add]
    ring

theorem site_eval {R : Type*} [CommRing R] [CharP R 2] (i : ZMod 2 →+* R)
    {u : ℕ} {q z : R} (hu : Odd u) (hq : q^u=1) (hzq : z*q=1) :
    q * eval₂RingHom i q (sitePoly u) =
      ∑ a ∈ range u, if a%2=(u-1)/2%2 then z^(pent a) else 0 := by
  rw [←endpoint_identity hu hq hzq]
  simp only [sitePoly,map_sum,map_prod,map_mul,map_pow,map_add,map_one,
    coe_eval₂RingHom,eval₂_X,mul_sum]
  simp_rw [site_row]
  apply sum_congr rfl
  intro n _
  rw [pow_succ]
  ring


end MockThetaEndpoint

namespace MockThetaEndpointH4
open Finset Polynomial MockThetaEndpoint

private lemma sum_two_mul_Icc (n : ℕ) : ∑ j ∈ Icc 1 n, 2 * j = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) :=
      (insert_Icc_right_eq_Icc_succ (a := 1) (b := n) (by simp)).symm
    rw [hstep, sum_insert (by simp), ih]
    ring

private lemma one_add_X_pow_monic_deg {j : ℕ} (hj : 1 ≤ j) :
    (1 + (X : (ZMod 2)[X]) ^ j).Monic ∧ (1 + (X : (ZMod 2)[X]) ^ j).natDegree = j := by
  have heq : (1 : (ZMod 2)[X]) + X ^ j = X ^ j + 1 := add_comm _ _
  rw [heq]
  have hlt : (1 : (ZMod 2)[X]).degree < ((X : (ZMod 2)[X]) ^ j).degree := by
    rw [degree_one, degree_X_pow]
    exact_mod_cast (show 0 < j by omega)
  refine ⟨(monic_X_pow j).add_of_left hlt, ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, natDegree_X_pow]; omega),
    natDegree_X_pow]

private lemma prod_den_monic_deg (r : ℕ) :
    (∏ j ∈ Icc 1 r, (1 + (X : (ZMod 2)[X]) ^ j) ^ 2).Monic ∧
      (∏ j ∈ Icc 1 r, (1 + (X : (ZMod 2)[X]) ^ j) ^ 2).natDegree = r * (r + 1) := by
  induction r with
  | zero => simp [monic_one]
  | succ r ih =>
    have hstep : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) :=
      (insert_Icc_right_eq_Icc_succ (a := 1) (b := r) (by simp)).symm
    rw [hstep, prod_insert (by simp)]
    obtain ⟨hm1, hd1⟩ := one_add_X_pow_monic_deg (j := r + 1) (by omega)
    have hm2 : ((1 + (X : (ZMod 2)[X]) ^ (r + 1)) ^ 2).Monic := hm1.pow 2
    have hd2 : ((1 + (X : (ZMod 2)[X]) ^ (r + 1)) ^ 2).natDegree = 2 * (r + 1) := by
      rw [hm1.natDegree_pow, hd1]
    refine ⟨hm2.mul ih.1, ?_⟩
    rw [hm2.natDegree_mul ih.1, hd2, ih.2]
    ring

private lemma natDegree_tail_den_le {m r : ℕ} (hmr : m ≤ r) :
    (∏ j ∈ Icc (m + 1) r, (1 + (X : (ZMod 2)[X]) ^ j) ^ 2).natDegree ≤
      r * (r + 1) - m * (m + 1) := by
  have h1 := Polynomial.natDegree_prod_le (Icc (m + 1) r) (fun j => (1 + (X : (ZMod 2)[X]) ^ j) ^ 2)
  have h2 : ∑ j ∈ Icc (m + 1) r, ((1 + (X : (ZMod 2)[X]) ^ j) ^ 2).natDegree =
      ∑ j ∈ Icc (m + 1) r, 2 * j := by
    apply sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ j := by simp only [mem_Icc] at hj; omega
    obtain ⟨hm, hd⟩ := one_add_X_pow_monic_deg hj1
    rw [hm.natDegree_pow, hd]
  have hunion : Icc 1 m ∪ Icc (m + 1) r = Icc 1 r := by
    ext j; simp only [mem_union, mem_Icc]; omega
  have hdisj : Disjoint (Icc 1 m) (Icc (m + 1) r) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [mem_Icc] at hj1 hj2; omega
  have hsum : ∑ j ∈ Icc 1 m, 2 * j + ∑ j ∈ Icc (m + 1) r, 2 * j = ∑ j ∈ Icc 1 r, 2 * j := by
    rw [← sum_union hdisj, hunion]
  rw [sum_two_mul_Icc, sum_two_mul_Icc] at hsum
  omega

private lemma X_pow_sub_one_eq_mul_cyclotomic {p : ℕ} (hp : p.Prime) :
    (X : (ZMod 2)[X]) ^ p - 1 = (X - 1) * cyclotomic p (ZMod 2) := by
  have h := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hp.pos (ZMod 2)
  rw [hp.divisors, prod_pair hp.ne_one.symm, cyclotomic_one] at h
  exact h.symm

private lemma eval_last_row {A : Type*} [CommRing A] [CharP A 2] (i : ZMod 2 →+* A)
    {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {q : A} (hq : q ^ p = 1) :
    (q - 1) * (∏ j ∈ Icc 1 (p - 1), (1 + q ^ j) ^ 2) = q - 1 := by
  have hu : Odd ((p - 1) + 1) := by
    rw [Nat.sub_add_cancel (by omega)]
    exact hp.odd_of_ne_two (by omega)
  have hlr := OMA.R_mo_262380_R1_H1_R1_H1_R1.last_row (p - 1) hu
  rw [Nat.sub_add_cancel (by omega)] at hlr
  have hdvd : (X : (ZMod 2)[X]) ^ p - 1 ∣
      (X - 1) * (X * (∏ j ∈ Icc 1 (p - 1), (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2) - 1) := by
    rw [X_pow_sub_one_eq_mul_cyclotomic hp]
    exact mul_dvd_mul_left (X - 1) hlr
  obtain ⟨k, hk⟩ := hdvd
  let f := eval₂RingHom i q
  have hfX : f X = q := eval₂_X i q
  have hev := congrArg f hk
  simp only [map_mul, map_sub, map_pow, map_one, map_prod, map_add, hfX, hq, sub_self,
    zero_mul] at hev
  rw [prod_mul_distrib, prod_const, Nat.card_Icc, show p - 1 + 1 - 1 = p - 1 by omega,
    ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), hq, one_mul] at hev
  exact sub_eq_zero.mp (by linear_combination hev)

private lemma prod_reflect {A : Type*} [CommRing A] {p m : ℕ} (hm : m < p)
    {q : A} (hq : q ^ p = 1) :
    (∏ j ∈ Icc 1 m, (1 + q ^ j) ^ 2) =
      q ^ (m * (m + 1)) * ∏ k ∈ Icc (p - m) (p - 1), (1 + q ^ k) ^ 2 := by
  have hfac : ∀ j ∈ Icc 1 m, (1 + q ^ j) ^ 2 = q ^ (2 * j) * (1 + q ^ (p - j)) ^ 2 := by
    intro j hj
    have hj' : 1 ≤ j ∧ j ≤ m := mem_Icc.mp hj
    have h1 : 1 + q ^ j = q ^ j * (1 + q ^ (p - j)) := by
      rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le (by omega), hq, add_comm]
    rw [h1, mul_pow, ← pow_mul, Nat.mul_comm j 2]
  rw [prod_congr rfl hfac, prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_two_mul_Icc]
  congr 1
  refine Finset.prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc] at hj ⊢
    omega
  · intro j1 hj1 j2 hj2 h
    simp only [mem_Icc] at hj1 hj2
    omega
  · intro k hk
    simp only [mem_Icc] at hk
    exact ⟨p - k, mem_Icc.mpr (by omega), by omega⟩
  · intro j _
    rfl

private lemma q_pow_single {p : ℕ} [NeZero p] (k : ℕ) :
    (AddMonoidAlgebra.single (-1 : ZMod p) (1 : ZMod 2)) ^ k =
      AddMonoidAlgebra.single (-(k : ZMod p)) (1 : ZMod 2) := by
  induction k with
  | zero =>
    simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    push_cast
    ring

private lemma z_pow_single {p : ℕ} [NeZero p] (k : ℕ) :
    (AddMonoidAlgebra.single (1 : ZMod p) (1 : ZMod 2)) ^ k =
      AddMonoidAlgebra.single (k : ZMod p) (1 : ZMod 2) := by
  induction k with
  | zero =>
    simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    push_cast
    ring

theorem H4_proof : OMA.R_mo_262380_R1_H1_R1_H1_R1.H4 := by
  intro p r L hp hp7 hr hL hdivL hdivC b h hbne
  let : NeZero p := ⟨by omega⟩
  have hu : Odd p := hp.odd_of_ne_two (by omega)
  let D : (ZMod 2)[X] := ∏ j ∈ Icc 1 r, (1 + (X : (ZMod 2)[X]) ^ j) ^ 2
  obtain ⟨Q, hQeq⟩ := hdivL
  -- Compute natDegree of Q and show 1 + r * (r + 1) ≤ L
  obtain ⟨hDmonic, hDdeg⟩ := prod_den_monic_deg r
  have hXm1monic : (X - 1 : (ZMod 2)[X]).Monic := monic_X_sub_C 1
  have hXm1deg : (X - 1 : (ZMod 2)[X]).natDegree = 1 := natDegree_X_sub_C 1
  have hXDmonic : ((X - 1 : (ZMod 2)[X]) * D).Monic := hXm1monic.mul hDmonic
  have hXDdeg : ((X - 1 : (ZMod 2)[X]) * D).natDegree = 1 + r * (r + 1) := by
    rw [hXm1monic.natDegree_mul hDmonic, hXm1deg, hDdeg]
  have hXLmonic : ((X : (ZMod 2)[X]) ^ L - 1).Monic := by
    have hlt : (1 : (ZMod 2)[X]).degree < ((X : (ZMod 2)[X]) ^ L).degree := by
      rw [degree_one, degree_X_pow]
      exact_mod_cast hL
    exact (monic_X_pow L).sub_of_left hlt
  have hXLdeg : ((X : (ZMod 2)[X]) ^ L - 1).natDegree = L := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one, natDegree_X_pow]; omega),
      natDegree_X_pow]
  have hQne : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, mul_zero] at hQeq
    exact hXLmonic.ne_zero hQeq
  have hLdeg : L = 1 + r * (r + 1) + Q.natDegree := by
    calc L = ((X : (ZMod 2)[X]) ^ L - 1).natDegree := hXLdeg.symm
      _ = (((X - 1 : (ZMod 2)[X]) * D) * Q).natDegree := by rw [hQeq]
      _ = ((X - 1 : (ZMod 2)[X]) * D).natDegree + Q.natDegree :=
        Polynomial.natDegree_mul hXDmonic.ne_zero hQne
      _ = 1 + r * (r + 1) + Q.natDegree := by rw [hXDdeg]
  -- Set up group algebra A = AddMonoidAlgebra (ZMod 2) (ZMod p)
  let A := AddMonoidAlgebra (ZMod 2) (ZMod p)
  let i : ZMod 2 →+* A := AddMonoidAlgebra.singleZeroRingHom
  let : CharP A 2 := charP_of_injective_ringHom i.injective 2
  let q : A := AddMonoidAlgebra.single (-1 : ZMod p) (1 : ZMod 2)
  let z : A := AddMonoidAlgebra.single (1 : ZMod p) (1 : ZMod 2)
  let f : (ZMod 2)[X] →+* A := eval₂RingHom i q
  have hq : q ^ p = 1 := by
    rw [q_pow_single, ZMod.natCast_self, neg_zero, AddMonoidAlgebra.one_def]
  have hzq : z * q = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, AddMonoidAlgebra.one_def]
  have hfX : f X = q := eval₂_X i q
  -- Evaluating (X^L - 1) * P_{p-1-r} at q gives 0
  let P : (ZMod 2)[X] := ∑ n ∈ range (p - 1 - r), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2
  have hXsub1_dvd : (X - 1 : (ZMod 2)[X]) ∣ X ^ L - 1 := ⟨D * Q, by rw [hQeq]; ring⟩
  have hXp_dvd : (X : (ZMod 2)[X]) ^ p - 1 ∣ (X ^ L - 1) * P := by
    rw [X_pow_sub_one_eq_mul_cyclotomic hp]
    exact mul_dvd_mul hXsub1_dvd hdivC
  have hkillP : (q ^ L - 1) * f P = 0 := by
    obtain ⟨K, hK⟩ := hXp_dvd
    have hev := congrArg f hK
    simp only [map_mul, map_sub, map_pow, map_one, hfX, hq, sub_self, zero_mul] at hev
    exact hev
  -- Define B and relate it to sitePoly p
  let B : A := ∑ a ∈ range p, if a % 2 = (p - 1) / 2 % 2 then z ^ (pent a) else 0
  have hsite : q * f (sitePoly p) = B := site_eval i hu hq hzq
  -- Split sitePoly p = P + tail
  have hsplit : sitePoly p = P +
      ∑ n ∈ Ico (p - 1 - r) p, ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2 := by
    simp only [sitePoly, P]
    exact (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  -- Rewrite (q^L - 1) * B as a sum over m ∈ range (r + 1)
  let Rm : ℕ → (ZMod 2)[X] := fun m =>
    (X - 1) * X ^ (m ^ 2) * (∏ j ∈ Icc (m + 1) r, (1 + (X : (ZMod 2)[X]) ^ j) ^ 2) * Q
  let R : (ZMod 2)[X] := ∑ m ∈ range (r + 1), Rm m
  have hfQL : q ^ L - 1 = (q - 1) * (∏ j ∈ Icc 1 r, (1 + q ^ j) ^ 2) * f Q := by
    have hev := congrArg f hQeq
    simp only [map_mul, map_sub, map_pow, map_one, map_prod, map_add, hfX] at hev
    exact hev
  have hterm : ∀ m ∈ range (r + 1),
      (q ^ L - 1) * (q * f (∏ j ∈ Icc 1 (p - 1 - m), (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2)) =
        f (Rm m) := by
    intro m hm
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hmp : m < p := lt_of_le_of_lt hmr hr
    -- Split ∏_{j=1}^r = ∏_{j=1}^m * ∏_{j=m+1}^r
    have hDsplit : (∏ j ∈ Icc 1 r, (1 + q ^ j) ^ 2) =
        (∏ j ∈ Icc 1 m, (1 + q ^ j) ^ 2) * (∏ j ∈ Icc (m + 1) r, (1 + q ^ j) ^ 2) := by
      have hu1 : Icc 1 m ∪ Icc (m + 1) r = Icc 1 r := by
        ext j; simp only [mem_union, mem_Icc]; omega
      have hd1 : Disjoint (Icc 1 m) (Icc (m + 1) r) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [mem_Icc] at hj1 hj2; omega
      rw [← prod_union hd1, hu1]
    -- Combine ∏_{j=1}^{p-1-m} and ∏_{k=p-m}^{p-1} into ∏_{j=1}^{p-1}
    have hfull : (∏ j ∈ Icc 1 (p - 1 - m), (1 + q ^ j) ^ 2) *
        (∏ k ∈ Icc (p - m) (p - 1), (1 + q ^ k) ^ 2) =
        ∏ j ∈ Icc 1 (p - 1), (1 + q ^ j) ^ 2 := by
      have hu2 : Icc 1 (p - 1 - m) ∪ Icc (p - m) (p - 1) = Icc 1 (p - 1) := by
        ext j; simp only [mem_union, mem_Icc]; omega
      have hd2 : Disjoint (Icc 1 (p - 1 - m)) (Icc (p - m) (p - 1)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [mem_Icc] at hj1 hj2; omega
      rw [← prod_union hd2, hu2]
    have hqpow : q ^ (p - m) * q ^ (m * (m + 1)) = q ^ (m ^ 2) := by
      rw [← pow_add, show p - m + m * (m + 1) = p + m ^ 2 by nlinarith [Nat.sub_add_cancel hmp.le],
        pow_add, hq, one_mul]
    have hrow : q * f (∏ j ∈ Icc 1 (p - 1 - m), (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2) =
        q ^ (p - m) * ∏ j ∈ Icc 1 (p - 1 - m), (1 + q ^ j) ^ 2 := by
      simp only [map_prod, map_mul, map_pow, map_add, map_one, hfX, prod_mul_distrib,
        prod_const, Nat.card_Icc]
      rw [show p - 1 - m + 1 - 1 = p - 1 - m by omega, ← mul_assoc, ← pow_succ',
        show p - 1 - m + 1 = p - m by omega]
    rw [hrow, hfQL, hDsplit, prod_reflect hmp hq]
    have hrearr :
        (q - 1) * (q ^ (m * (m + 1)) * (∏ k ∈ Icc (p - m) (p - 1), (1 + q ^ k) ^ 2) *
          (∏ j ∈ Icc (m + 1) r, (1 + q ^ j) ^ 2)) * f Q *
          (q ^ (p - m) * ∏ j ∈ Icc 1 (p - 1 - m), (1 + q ^ j) ^ 2) =
        ((q - 1) * ((∏ j ∈ Icc 1 (p - 1 - m), (1 + q ^ j) ^ 2) *
          (∏ k ∈ Icc (p - m) (p - 1), (1 + q ^ k) ^ 2))) *
          (q ^ (p - m) * q ^ (m * (m + 1))) *
          (∏ j ∈ Icc (m + 1) r, (1 + q ^ j) ^ 2) * f Q := by ring
    rw [hrearr, hfull, eval_last_row i hp hp7 hq, hqpow]
    simp only [Rm, map_mul, map_sub, map_pow, map_one, map_prod, map_add, hfX]
  -- Put the sum together: (q^L - 1) * B = f R
  have hmain : (q ^ L - 1) * B = f R := by
    rw [← hsite, hsplit, map_add, mul_add, mul_add,
      show (q ^ L - 1) * (q * f P) = q * ((q ^ L - 1) * f P) by ring,
      hkillP, mul_zero, zero_add]
    simp only [R, map_sum, mul_sum]
    symm
    refine Finset.sum_bij (fun m _ => p - 1 - m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [mem_range] at hm
      simp only [mem_Ico]
      omega
    · intro m1 hm1 m2 hm2 heq
      simp only [mem_range] at hm1 hm2
      omega
    · intro n hn
      simp only [mem_Ico] at hn
      exact ⟨p - 1 - n, mem_range.mpr (by omega), by omega⟩
    · intro m hm
      exact (hterm m hm).symm
  -- Degree bound: R.natDegree ≤ L
  have hRdeg : R.natDegree ≤ L := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hd1 := Polynomial.natDegree_mul_le (p := (X - 1 : (ZMod 2)[X]) * X ^ (m ^ 2) *
      ∏ j ∈ Icc (m + 1) r, (1 + (X : (ZMod 2)[X]) ^ j) ^ 2) (q := Q)
    have hd2 := Polynomial.natDegree_mul_le (p := (X - 1 : (ZMod 2)[X]) * X ^ (m ^ 2))
      (q := ∏ j ∈ Icc (m + 1) r, (1 + (X : (ZMod 2)[X]) ^ j) ^ 2)
    have hd3 := Polynomial.natDegree_mul_le (p := (X - 1 : (ZMod 2)[X])) (q := X ^ (m ^ 2))
    have htail := natDegree_tail_den_le hmr
    have hm2le : m * (m + 1) ≤ r * (r + 1) := by nlinarith
    have hdeg_Xm : ((X : (ZMod 2)[X]) ^ (m ^ 2)).natDegree = m ^ 2 := natDegree_X_pow _
    have hcalc : 1 + m ^ 2 + (r * (r + 1) - m * (m + 1)) + Q.natDegree ≤ L := by
      have : m ^ 2 ≤ m * (m + 1) := by nlinarith
      omega
    change (Rm m).natDegree ≤ L
    dsimp only [Rm]
    omega
  -- Compute coefficient h of (q^L - 1) * B
  have hBcoeff : ∀ x : ZMod p, B.coeff x = b x := by
    intro x
    rw [show B = _ from rfl, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [b]
    apply sum_congr rfl
    intro a _
    rw [z_pow_single]
    by_cases ha : a % 2 = (p - 1) / 2 % 2 <;>
      simp [ha, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, pent]
  have hqLBcoeff : (q ^ L * B).coeff h = b (h + (L : ZMod p)) := by
    rw [mul_comm, q_pow_single, AddMonoidAlgebra.coeff_mul_single_apply, neg_neg, mul_one, hBcoeff]
  have hLHS : ((q ^ L - 1) * B).coeff h = b (h + (L : ZMod p)) + b h := by
    rw [CharTwo.sub_eq_add, add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hqLBcoeff, hBcoeff]
  -- Expand f R in terms of coefficients of R up to degree L
  have hRexpand : R = ∑ j ∈ range (L + 1), C (R.coeff j) * X ^ j := by
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' R (L + 1) (Nat.lt_succ_of_le hRdeg)
  have hfR : f R = ∑ j ∈ range (L + 1), AddMonoidAlgebra.single (-(j : ZMod p)) (R.coeff j) := by
    conv_lhs => rw [hRexpand]
    simp only [map_sum, map_mul, map_pow, hfX]
    apply sum_congr rfl
    intro j _
    have hC : f (C (R.coeff j)) = AddMonoidAlgebra.single (0 : ZMod p) (R.coeff j) := by
      rw [coe_eval₂RingHom, eval₂_C]
      rfl
    rw [hC, q_pow_single, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have hRHS_ne : (∑ j ∈ range (L + 1),
      (AddMonoidAlgebra.single (-(j : ZMod p)) (R.coeff j)).coeff h) ≠ 0 := by
    have heq : (∑ j ∈ range (L + 1),
        (AddMonoidAlgebra.single (-(j : ZMod p)) (R.coeff j)).coeff h) = (f R).coeff h := by
      rw [hfR, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [heq, ← hmain, hLHS]
    exact hbne
  obtain ⟨j, hjmem, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hRHS_ne
  refine ⟨j, Nat.lt_succ_iff.mp (mem_range.mp hjmem), ?_⟩
  by_contra hne
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hne, ↓reduceIte] at hjne
  exact hjne rfl

end MockThetaEndpointH4

theorem OMA.solution : OMA.R_mo_262380_R1_H1_R1_H1_R1.H4 :=
  MockThetaEndpointH4.H4_proof
