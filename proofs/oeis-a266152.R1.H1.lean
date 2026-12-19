import OMAReductions.R_oeis_a266152_R1

-- Credit: @damred
/-!
# Positive rational solutions of x⁴ − y³ + z² = m

This is the signed companion to the Laurent identity for A350714.
Related: #283999 treats the nonnegative 4-3-2 problem using @vavo's
different polynomial identity. Here the sign requirements are different:
all three bases must be strictly positive and the cube is subtracted.

Substitute t = -p/(10p+r) in the Laurent identity and clear denominators.
The resulting binary forms A,B,C have positive coefficients. Their
weighted norm has a single sign-changing linear factor, 333r-3170p,
so a suitable choice of p,r works for every m, even m = 0.
-/

namespace Signed432

def D (p r : ℤ) : ℤ := 31250*p*(10*p+r)

def A (p r : ℤ) : ℤ := 785050*p^2 + 108010*p*r + 3263*r^2

def B (p r : ℤ) : ℤ :=
  428343752500*p^4 + 125678576000*p^3*r + 13641916400*p^2*r^2 +
    641244760*p*r^3 + 10647169*r^4

def C (p r : ℤ) : ℤ :=
  203574606250125000*p^6 + 101495061986950000*p^5*r +
    20187023481737500*p^4*r^2 + 2052577623690000*p^3*r^3 +
    112433630689250*p^2*r^4 + 3138572477820*p*r^5 + 34741712447*r^6

set_option maxHeartbeats 1000000 in
lemma identity (p r : ℤ) :
    5^12 * (D p r ^ 2 * A p r ^ 4 - B p r ^ 3 + C p r ^ 2) =
      46656 * (333*r - 3170*p) * (31250*p) * D p r ^ 5 := by
  unfold D A B C
  ring

private lemma scale (m l p r d a b c : ℤ)
    (h : 5^12 * (d^2*a^4-b^3+c^2) = 46656*(333*r-3170*p)*(31250*p)*d^5)
    (hs : 46656*l^12*(333*r-3170*p) = m*(10*p+r))
    (hd : d = 31250*p*(10*p+r)) :
    (a*d^2*(5*l)^3)^4 - (b*d^2*(5*l)^4)^3 + (c*d^3*(5*l)^6)^2 = m*d^12 := by
  calc
    _ = 5^12 * (d^2*a^4-b^3+c^2) * (l^12*d^6) := by ring
    _ = 46656*l^12*(333*r-3170*p)*(31250*p)*d^11 := by rw [h];ring
    _ = m*(31250*p*(10*p+r))*d^11 := by rw [hs];ring
    _ = _ := by rw [←hd];ring

theorem signed (m : ℤ) :
    ∃ d x y z : ℕ, 0<d ∧ 0<x ∧ 0<y ∧ 0<z ∧
      (x:ℤ)^4-(y:ℤ)^3+(z:ℤ)^2 = m*(d:ℤ)^12 := by
  have hm0 := abs_nonneg m
  have hm1 := le_abs_self m
  have hm2 := neg_le_abs m
  let l := |m| + 1
  have hl : 1 ≤ l := by unfold l;omega
  have hb : |m| < l^12 := by
    exact lt_of_lt_of_le (show |m| < l by unfold l;omega)
      (le_self_pow₀ hl (by decide : (12:ℕ) ≠ 0))
  let p := 333*46656*l^12-m
  let r := 3170*46656*l^12+10*m
  have hp : 0 < p := by unfold p;omega
  have hr : 0 < r := by unfold r;omega
  have hs : 46656*l^12*(333*r-3170*p) = m*(10*p+r) := by unfold p r;ring
  let d := D p r
  let x := A p r*d^2*(5*l)^3
  let y := B p r*d^2*(5*l)^4
  let z := C p r*d^3*(5*l)^6
  have hd : 0 < d := by unfold d D;positivity
  have hl' : 0 < l := by omega
  have hx : 0 < x := by unfold x A;positivity
  have hy : 0 < y := by unfold y B;positivity
  have hz : 0 < z := by unfold z C;positivity
  refine ⟨d.natAbs,x.natAbs,y.natAbs,z.natAbs,by omega,by omega,by omega,by omega,?_⟩
  rw [Int.natAbs_of_nonneg hx.le,Int.natAbs_of_nonneg hy.le,
    Int.natAbs_of_nonneg hz.le,Int.natAbs_of_nonneg hd.le]
  exact scale m l p r d (A p r) (B p r) (C p r) (identity p r) hs rfl

end Signed432

theorem OMA.solution : OMA.R_oeis_a266152_R1.H1 := by
  intro m _ _
  exact Signed432.signed m
