import OMAReductions.R_oeis_a254661_R3
import Mathlib

-- Reduction oeis-a254661.R3.H2.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A254661
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/285451
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/350320

/-!
# Coefficient 2 and the second pentagonal numbers

The parent supplies a representation N = x² + 3y² + 12z² for N = 6n + 1.
To get the plus sign in the pentagonal term it suffices to arrange
x ≡ 1 modulo 3 and x+3y > 0. I first handle every odd n by a pair of
explicit changes of variables. In any hypothetical exception, y is
even. This gives a symmetric form x² + 12u² + 12v². In the orientation
x ≡ 2 modulo 3 a missing representation would force x > 6|u| and x > 6|v|.

I rule out all such exceptions when -N is a square modulo 7 (including
zero), or a nonzero square modulo 11. For each modulus a table covers
the corresponding triples by linear congruences. Each congruence
provides an integral image under a rational isometry, contradicting
one of the four strict inequalities.

The first two hypotheses concern further isometries with denominators
5, 17 and 19. The last is restricted to the surviving even indices.
-/

namespace OMA.R_oeis_a254661_R3_H2_R1

open OMA.R_oeis_a254661_R3

/-- The two rotations fixing the first coordinate. -/
def H1 : Prop :=
  ∀ N : ℤ, (¬∃ a : ℤ, N=a^2) →
    (N%5 ∈ ([1,4] : List ℤ) ∨ N%17 ∈ ([1,2,4,8,9,13,15,16] : List ℤ)) →
    (∃ x y z : ℤ, x^2+12*y^2+12*z^2=N ∧ x%3=2) → ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v

/-- A pair of rotations with a common exceptional direction. -/
def H2 : Prop :=
  ∀ N : ℤ, N%2=1 → N%19 ∈ ([2,3,8,10,12,13,14,15,18] : List ℤ) →
    (∃ x y z : ℤ, x^2+12*y^2+12*z^2=N ∧ x%3=2) → ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v

/-- Only the remaining even indices. -/
def H3 : Prop :=
  ∀ n : ℕ, 10^9 < n → Squarefree (6*n+1) → n%2=0 →
    let N : ℤ := 6*(n:ℤ)+1
    N%5 ∉ ([1,4] : List ℤ) → N%7 ∉ ([0,3,5,6] : List ℤ) →
    N%11 ∉ ([2,6,7,8,10] : List ℤ) → N%17 ∉ ([1,2,4,8,9,13,15,16] : List ℤ) →
    N%19 ∉ ([2,3,8,10,12,13,14,15,18] : List ℤ) →
    ∃ t j k : ℕ, n=t*(t+1)/2+2*j^2+k*(3*k+1)/2

/-- Both even-x cases admit a direct change of variables.
The choice between the two maps depends only on the parities of x/2 and z. -/
private theorem even_case {N x y z : ℤ} (ep : x%2=0) (op : y%2=1)
    (h : x^2+3*y^2+12*z^2=N) (hs : x%3=2)
    (hx : 3*y < x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∃ a b c : ℤ, a^2+3*b^2+12*c^2=N ∧ 0 < a+3*b ∧ a%3=1 := by
  obtain ⟨u,rfl⟩ := Int.dvd_of_emod_eq_zero ep
  by_cases p : 2 ∣ u-z
  · obtain ⟨d,hd⟩ := p
    refine ⟨u+3*z,y,d,?_,by omega,by omega⟩
    have t : u=2*d+z := by omega
    rw [t] at h ⊢
    linarith only [h]
  obtain ⟨s,e,d,hd⟩ : ∃ s : ℤ, (s=y ∨ s= -y) ∧ ∃ d : ℤ, u-s-3*z=4*d := by
    have a : 4 ∣ u-y-3*z ∨ 4 ∣ u-(-y)-3*z := by omega
    rcases a with a|a
    · exact ⟨y,.inl rfl,a⟩
    · exact ⟨-y,.inr rfl,a⟩
  have r : s^2=y^2 := by rcases e with rfl|rfl <;> simp
  have l : s ≤ y := by omega
  refine ⟨-(2*d+2*s),u+z,d,?_,by omega,by omega⟩
  have t : u=4*d+s+3*z := by omega
  rw [t] at h ⊢
  linarith only [h,r]

/-- If every orientation fails, then the first coordinate dominates both
other coordinates. Both signs and the swap of the other coordinates are free. -/
theorem narrow {N x y z : ℤ}
    (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2) :
    6*y < x ∧ -6*y < x ∧ 6*z < x ∧ -6*z < x := by
  have f {a b : ℤ} (u : x^2+12*a^2+12*b^2=N) : 6*a < x := by
    have l : ¬x < 6*a := fun r => bad ⟨x,a,b,u,h,r⟩
    omega
  exact ⟨f e,by have := f (a:=-y) (b:=z) (by simpa using e);omega,
    f (b:=y) (by linarith),by have := f (a:=-z) (b:=y) (by linarith);omega⟩

theorem turn {N : ℤ} (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (p A B C : ℤ) (hp : 0 < p) (h3 : p%3 ≠ 0)
    (u : p ∣ A) (v : p ∣ B) (w : p ∣ C) (res : A%3=(2*p)%3)
    (e : A^2+12*B^2+12*C^2=p^2*N) :
    6*B < A ∧ -6*B < A ∧ 6*C < A ∧ -6*C < A := by
  obtain ⟨x,rfl⟩ := u
  obtain ⟨y,rfl⟩ := v
  obtain ⟨z,rfl⟩ := w
  have h : x%3=2 := by
    rw [Int.mul_emod,Int.mul_emod 2] at res
    rcases (show p%3=1 ∨ p%3=2 by omega) with r|r <;> rw [r] at res <;> omega
  have en : x^2+12*y^2+12*z^2=N := by
    apply mul_left_cancel₀ (by positivity : p^2≠0)
    rw [←e]
    ring
  obtain ⟨a,b,c,d⟩ := narrow bad en h
  rw [mul_left_comm 6,mul_left_comm (-6),mul_left_comm 6 p z,mul_left_comm (-6) p z]
  exact ⟨mul_lt_mul_of_pos_left a hp,mul_lt_mul_of_pos_left b hp,
    mul_lt_mul_of_pos_left c hp,mul_lt_mul_of_pos_left d hp⟩

theorem reduce_form {N x y z : ℤ} (p : ℤ) (e : x^2+12*y^2+12*z^2=N) :
    ((x%p)^2+12*(y%p)^2+12*(z%p)^2)%p=N%p := by
  rw [←e]
  exact (((Int.mod_modEq x p).pow 2).add (((Int.mod_modEq y p).pow 2).mul_left 12)).add
    (((Int.mod_modEq z p).pow 2).mul_left 12)

private theorem plane7_0 {N x y z : ℤ}
    (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (d : 7 ∣ x+y+z) : False := by
  have b := narrow bad e h
  have c := turn bad 7 (-5*x-12*y-12*z) (x-6*y+z) (x+y-6*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by linear_combination 7^2*e)
  omega

private theorem plane7_1 {N x y z : ℤ}
    (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (d : 7 ∣ x+3*y) : False := by
  have b := narrow bad e h
  have c := turn bad 7 (x+24*y) (7*z) (2*x-y) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by linear_combination 7^2*e)
  omega

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
private theorem table7 :
    ∀ i : ℕ, i < 7 → ∀ j : ℕ, j < 7 → ∀ k : ℕ, k < 7 →
    let x := (i:ℤ)
    let y := (j:ℤ)
    let z := (k:ℤ)
    (x^2+12*y^2+12*z^2)%7 ∈ ([0,3,5,6] : List ℤ) →
      (7 ∣ x+y+z) ∨
      (7 ∣ x+y-z) ∨
      (7 ∣ x-y+z) ∨
      (7 ∣ x-y-z) ∨
      (7 ∣ x+3*y) ∨
      (7 ∣ x-3*y) ∨
      (7 ∣ x+3*z) ∨
      (7 ∣ x-3*z) := by
  dsimp only
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem case7 {N x y z : ℤ} (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (r : N%7 ∈ ([0,3,5,6] : List ℤ)) :
    False := by
  have lt (t : ℤ) : (t%7).toNat < 7 := by omega
  have w := table7 _ (lt x) _ (lt y) _ (lt z)
  dsimp only at w
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega),reduce_form _ e] at w
  rcases w r with d|d|d|d|d|d|d|d
  · exact plane7_0 (y:=y) (z:=z) bad e h (by omega)
  · exact plane7_0 (y:=y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exact plane7_0 (y:=-y) (z:=z) bad (by linarith only [e]) h (by omega)
  · exact plane7_0 (y:=-y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exact plane7_1 (y:=y) (z:=z) bad e h (by omega)
  · exact plane7_1 (y:=-y) (z:=z) bad (by linarith only [e]) h (by omega)
  · exact plane7_1 (y:=z) (z:=y) bad (by linarith only [e]) h (by omega)
  · exact plane7_1 (y:=-z) (z:=y) bad (by linarith only [e]) h (by omega)

private theorem plane11_0 {N x y z : ℤ}
    (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (d : 11 ∣ x+3*y+z) : False := by
  have b := narrow bad e h
  have c := turn bad 11 (-x-36*y-12*z) (x+3*y-10*z) (3*x-2*y+3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by linear_combination 11^2*e)
  omega

private theorem plane11_1 {N x y z : ℤ}
    (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2) (hy : 0 ≤ y)
    (d : 11 ∣ x+4*y+4*z) : False := by
  have b := narrow bad e h
  have c := turn bad 11 (5*x-24*y-24*z) (2*x-3*y+8*z) (2*x+8*y-3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by linear_combination 11^2*e)
  omega

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
private theorem table11 :
    ∀ i : ℕ, i < 11 → ∀ j : ℕ, j < 11 → ∀ k : ℕ, k < 11 →
    let x := (i:ℤ)
    let y := (j:ℤ)
    let z := (k:ℤ)
    (x^2+12*y^2+12*z^2)%11 ∈ ([2,6,7,8,10] : List ℤ) →
      (11 ∣ x+3*y+z) ∨
      (11 ∣ x+3*y-z) ∨
      (11 ∣ x-3*y+z) ∨
      (11 ∣ x-3*y-z) ∨
      (11 ∣ x+y+3*z) ∨
      (11 ∣ x-y+3*z) ∨
      (11 ∣ x+y-3*z) ∨
      (11 ∣ x-y-3*z) ∨
      (11 ∣ x+4*y+4*z) ∨
      (11 ∣ x+4*y-4*z) ∨
      (11 ∣ x-4*y+4*z) := by
  dsimp only
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem case11 {N x y z : ℤ} (bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v)
    (e : x^2+12*y^2+12*z^2=N) (h : x%3=2)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (r : N%11 ∈ ([2,6,7,8,10] : List ℤ)) :
    False := by
  have lt (t : ℤ) : (t%11).toNat < 11 := by omega
  have w := table11 _ (lt x) _ (lt y) _ (lt z)
  dsimp only at w
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega),reduce_form _ e] at w
  rcases w r with d|d|d|d|d|d|d|d|d|d|d
  · exact plane11_0 (y:=y) (z:=z) bad e h (by omega)
  · exact plane11_0 (y:=y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exact plane11_0 (y:=-y) (z:=z) bad (by linarith only [e]) h (by omega)
  · exact plane11_0 (y:=-y) (z:=-z) bad (by linarith only [e]) h (by omega)
  · exact plane11_0 (y:=z) (z:=y) bad (by linarith only [e]) h (by omega)
  · exact plane11_0 (y:=z) (z:=-y) bad (by linarith only [e]) h (by omega)
  · exact plane11_0 (y:=-z) (z:=y) bad (by linarith only [e]) h (by omega)
  · exact plane11_0 (y:=-z) (z:=-y) bad (by linarith only [e]) h (by omega)
  · exact plane11_1 (y:=y) (z:=z) bad e h hy (by omega)
  · exact plane11_1 (y:=y) (z:=-z) bad (by linarith only [e]) h hy (by omega)
  · exact plane11_1 (y:=z) (z:=-y) bad (by linarith only [e]) h hz (by omega)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a254661_R3.H2 := by
  intro axis tilted tail n lo free
  let N : ℤ := 6*(n:ℤ)+1
  obtain ⟨x,b,c,he,hx⟩ := Pentagon.form2 (m:=6*n+1) (by omega)
  let y := |b|
  let z := |c|
  have hy : 0 ≤ y := abs_nonneg _
  have hz : 0 ≤ z := abs_nonneg _
  have en : x^2+3*y^2+12*z^2=N := by
    unfold y z N
    rw [sq_abs,sq_abs,he]
    push_cast
    rfl
  by_contra fail
  have nope : ¬∃ a b c : ℤ, a^2+3*b^2+12*c^2=N ∧ 0 < a+3*b ∧ a%3=1 := by
    rintro ⟨u,v,w,h,hv,hu⟩
    exact fail (Pentagon.plus_form (n:=n) (c:=2) (x:=u) (y:=v) (z:=w)
      (by norm_num;exact h) hv hu)
  have hr : x%3=2 := by
    have e := Pentagon.square3 x
    have u : x%3 ≠ 1 := fun h => nope ⟨x,y,z,en,by omega,h⟩
    unfold N at en
    omega
  have lean : 3*y < x := by
    by_contra! d
    exact nope ⟨-x,y,z,by simpa only [neg_sq] using en,by omega,by omega⟩
  have parity := Pentagon.square4 x
  have parity' := Pentagon.square4 y
  have even : y%2=0 := by
    by_contra! odd
    have ep : x%2=0 := by unfold N at en;omega
    exact nope (even_case ep (by omega) en hr lean hy hz)
  have n0 : n%2=0 := by unfold N at en;omega
  obtain ⟨d,hd⟩ := Int.dvd_of_emod_eq_zero even
  have f : x^2+12*d^2+12*z^2=N := by rw [hd] at en;linarith only [en]
  have rep : ∃ x y z : ℤ, x^2+12*y^2+12*z^2=N ∧ x%3=2 := ⟨x,d,z,f,hr⟩
  have bad : ¬ ∃ u v w : ℤ, u^2+12*v^2+12*w^2=N ∧ u%3=2 ∧ u < 6*v := by
    rintro ⟨u,v,w,h,r,l⟩
    exact nope ⟨-u,2*v,w,by linarith only [h],by omega,by omega⟩
  have ns : ¬∃ a : ℤ, N=a^2 := by
    rintro ⟨a,ea⟩
    have k : 6*n+1=a.natAbs*a.natAbs := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [←pow_two,sq_abs]
      exact ea
    have o := Nat.isUnit_iff.mp (free a.natAbs (dvd_of_eq k.symm))
    rw [o] at k
    omega
  have r5 : N%5 ∉ ([1,4] : List ℤ) := fun h => bad (axis N ns (.inl h) rep)
  have r7 : N%7 ∉ ([0,3,5,6] : List ℤ) := case7 bad f hr
  have r11 : N%11 ∉ ([2,6,7,8,10] : List ℤ) := case11 bad f hr (by omega) hz
  have r17 : N%17 ∉ ([1,2,4,8,9,13,15,16] : List ℤ) := fun h => bad (axis N ns (.inr h) rep)
  have r19 : N%19 ∉ ([2,3,8,10,12,13,14,15,18] : List ℤ) := fun h =>
    bad (tilted N (by unfold N;omega) h rep)
  exact fail (tail n lo free n0 r5 r7 r11 r17 r19)

end OMA.R_oeis_a254661_R3_H2_R1
