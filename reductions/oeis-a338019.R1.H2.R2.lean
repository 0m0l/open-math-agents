import OMAReductions.R_oeis_a338019_R1
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
The vector (3, 10, 36, 0) has squared length 1405. Its four-square identity
turns the square condition into a three-square representation in a lattice.
Only two divisibility tests are needed for the inverse transformation.
If 1396 n ≤ s⁴, the first three inverse coordinates are automatically nonnegative.
Source: https://oeis.org/A338019
-/

namespace OMA.R_oeis_a338019_R1_H2_R2

private theorem inverse_coordinates (a b c d : ℤ)
    (hy : (1405 : ℤ) ∣ 10*a + 3*b - 36*d)
    (hz : (1405 : ℤ) ∣ 36*a + 3*c + 10*d) :
    ∃ x y z w : ℤ, 3*a-10*b-36*c = 1405*x ∧ 10*a+3*b-36*d = 1405*y ∧
      36*a+3*c+10*d = 1405*z ∧ 36*b-10*c+3*d = 1405*w := by
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  refine ⟨(3*a-10*b-36*c)-468*(a-10*y-36*z), y, z,
    (36*b-10*c+3*d)-468*(d+36*y-10*z), ?_, hy, hz, ?_⟩ <;> linarith only [hy,hz]

private theorem coordinates_nonnegative {n a x y z w : ℤ}
    (ha : 0 < a) (size : n = x^2+y^2+z^2+w^2)
    (linear : 3*x+10*y+36*z = a) (lower : 1396*n ≤ a^2) :
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  have limit (u : ℤ) (bound : u^2 ≤ 1396*n) : u ≤ a := by
    by_contra! above
    have positive := mul_pos (show 0 < u-a by omega) (show 0 < u+a by omega)
    nlinarith only [positive,bound,lower]
  have bx := limit (10*y+36*z) (by
    nlinarith only [size,sq_nonneg (36*y-10*z),sq_nonneg x,sq_nonneg w])
  have by' := limit (3*x+36*z) (by
    nlinarith only [size,sq_nonneg (36*x-3*z),sq_nonneg x,sq_nonneg z,sq_nonneg y,sq_nonneg w])
  have bz := limit (3*x+10*y) (by
    nlinarith only [size,sq_nonneg (10*x-3*y),sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w])
  exact ⟨by omega,by omega,by omega⟩

/-- In the interval 1396 n ≤ s⁴ ≤ 1405 n, a ternary representation with the
two congruences gives the required nonnegative four-square witness. -/
theorem ternary_to_four {n s : ℕ} (positive : 0 < s) (lower : 1396*n ≤ s^4)
    (rep : ∃ b c d : ℤ, (s : ℤ)^4 + b^2 + c^2 + d^2 = 1405*n ∧
      (1405 : ℤ) ∣ 10*(s : ℤ)^2 + 3*b - 36*d ∧
      (1405 : ℤ) ∣ 36*(s : ℤ)^2 + 3*c + 10*d) :
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
      0 < 3*x + 10*y + 36*z ∧ IsSquare (3*x + 10*y + 36*z) := by
  obtain ⟨b,c,d,tot,hy,hz⟩ := rep
  let a : ℤ := (s : ℤ)^2
  obtain ⟨x,y,z,w,hx,hy',hz',hw⟩ := inverse_coordinates a b c d hy hz
  have tot' : a^2+b^2+c^2+d^2 = 1405*n := by simpa [a,←pow_mul] using tot
  have norm : (1405*x)^2+(1405*y)^2+(1405*z)^2+(1405*w)^2 = 1405*(1405*(n : ℤ)) := by
    rw [←hx,←hy',←hz',←hw,←tot']
    ring
  have size : (n : ℤ) = x^2+y^2+z^2+w^2 := by nlinarith only [norm]
  have linear : 3*x+10*y+36*z = a := by linarith only [hx,hy',hz']
  have ha : 0 < a := by dsimp [a]; positivity
  have lower' : (1396 : ℤ)*n ≤ a^2 := by
    have h : (1396 : ℤ)*n ≤ (s : ℤ)^4 := by exact_mod_cast lower
    simpa [a,←pow_mul] using h
  obtain ⟨nx,ny,nz⟩ := coordinates_nonnegative ha size linear lower'
  refine ⟨x.toNat,y.toNat,z.toNat,w.natAbs,?_,?_,s,?_⟩
  · zify
    simpa only [Int.toNat_of_nonneg nx,Int.toNat_of_nonneg ny,Int.toNat_of_nonneg nz,
      Int.natCast_natAbs,sq_abs] using size
  · zify
    simpa only [Int.toNat_of_nonneg nx,Int.toNat_of_nonneg ny,Int.toNat_of_nonneg nz]
      using (show 0 < 3*x+10*y+36*z by omega)
  · zify
    simpa only [Int.toNat_of_nonneg nx,Int.toNat_of_nonneg ny,Int.toNat_of_nonneg nz,a,pow_two] using linear

/-- The ternary equation and the same two congruences are necessary for every witness. -/
theorem represented_ternary {n : ℕ}
    (h : ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
      0 < 3*x + 10*y + 36*z ∧ IsSquare (3*x + 10*y + 36*z)) :
    ∃ s : ℕ, 0 < s ∧ ∃ b c d : ℤ, (s : ℤ)^4 + b^2 + c^2 + d^2 = 1405*n ∧
      (1405 : ℤ) ∣ 10*(s : ℤ)^2 + 3*b - 36*d ∧
      (1405 : ℤ) ∣ 36*(s : ℤ)^2 + 3*c + 10*d := by
  obtain ⟨x,y,z,w,size,pos,s,hs⟩ := h
  have linear : 3*(x : ℤ)+10*y+36*z = (s : ℤ)^2 := by exact_mod_cast (hs.trans (pow_two s).symm)
  have norm : (n : ℤ) = (x : ℤ)^2+(y : ℤ)^2+(z : ℤ)^2+(w : ℤ)^2 := by exact_mod_cast size
  have hspos : 0 < s := by
    cases s with
    | zero => simp at hs; omega
    | succ _ => omega
  refine ⟨s,hspos,-10*(x : ℤ)+3*y+36*w,-36*(x : ℤ)+3*z-10*w,-36*(y : ℤ)+10*z+3*w,?_,?_,?_⟩
  · rw [show (s : ℤ)^4 = ((s : ℤ)^2)^2 by ring,←linear,norm]
    ring
  · refine ⟨(y : ℤ),?_⟩
    rw [←linear]
    ring
  · refine ⟨(z : ℤ),?_⟩
    rw [←linear]
    ring

private theorem fourth_mod (s : ℕ) : s^4%8 = if s%2=0 then 0 else 1 := by
  have table : ∀ r : Fin 8, r.val^4%8 = if r.val%2=0 then 0 else 1 := by decide
  have h := table ⟨s%8,Nat.mod_lt _ (by decide)⟩
  change (s%8)^4%8 = (if s%8%2=0 then 0 else 1) at h
  rw [Nat.pow_mod]
  rw [show s%8%2=s%2 by omega] at h
  exact h

private theorem window_growth (d : ℕ) : 1396*(1301+d)^4 ≤ 1405*(1299+d)^4 := by
  calc
    1396*(1301+d)^4 ≤ 1396*(1301+d)^4 +
        (1089788694809 + 22287849196*d + 47564454*d^2 + 35596*d^3 + 9*d^4) := Nat.le_add_right _ _
    _ = 1405*(1299+d)^4 := by ring

/-- Every integer in the large range admits a fourth power in the required interval.
The difference avoids both multiples of four and the residue seven modulo eight. -/
theorem eligible_fourth (n : ℕ) (large : 1300^4 ≤ 1405*n) (eight : ¬8 ∣ n) :
    ∃ s : ℕ, 0 < s ∧ 1396*n ≤ s^4 ∧ s^4 ≤ 1405*n ∧
      (1405*n-s^4)%4 ≠ 0 ∧ (1405*n-s^4)%8 ≠ 7 := by
  let k := Nat.sqrt (Nat.sqrt (1405*n))
  have root (a : ℕ) : a ≤ k ↔ a^4 ≤ 1405*n := by
    dsimp [k]
    rw [Nat.le_sqrt',Nat.le_sqrt']
    norm_num [←pow_mul]
  have hk : 1300 ≤ k := (root _).2 large
  have upper : 1405*n < (k+1)^4 := by
    by_contra! counter
    have bad := (root (k+1)).2 counter
    omega
  let d := k-1300
  have kd : k=1300+d := by dsimp [d]; omega
  let p : ℕ := if n%8=3 ∨ n%8=4 then 1 else 0
  have small : p < 2 := by dsimp [p]; split <;> decide
  let s := if k%2=p then k else k-1
  have sl : 1299+d ≤ s := by dsimp [s]; split <;> omega
  have sr : s ≤ k := by dsimp [s]; split <;> omega
  have parity : s%2=p := by dsimp [s]; split <;> omega
  have inRange : s^4 ≤ 1405*n := (root s).1 sr
  have bound : 1405*(1396*n) ≤ 1405*s^4 := by
    calc
      1405*(1396*n) = 1396*(1405*n) := by ring
      _ ≤ 1396*(1301+d)^4 := by
        apply Nat.mul_le_mul_left
        rw [show 1301+d=k+1 by omega]
        exact upper.le
      _ ≤ 1405*(1299+d)^4 := window_growth d
      _ ≤ 1405*s^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sl 4)
  refine ⟨s,by omega,by omega,inRange,?_⟩
  have nonzero : n%8 ≠ 0 := fun h => eight (Nat.dvd_of_mod_eq_zero h)
  have r := fourth_mod s
  rw [parity] at r
  by_cases choose : n%8=3 ∨ n%8=4
  · simp [p,choose] at r
    constructor <;> omega
  · simp [p,choose] at r
    constructor <;> omega

/-- An unconditional infinite family useful for the bounded part. -/
theorem fourth_plus_square (k w : ℕ) (hk : 0 < k) :
    ∃ x y z v : ℕ, k^4+w^2 = x^2 + y^2 + z^2 + v^2 ∧
      0 < 3*x + 10*y + 36*z ∧ IsSquare (3*x + 10*y + 36*z) := by
  refine ⟨0,0,k^2,w,by ring,by positivity,6*k,?_⟩
  ring

/-- The bounded portion below the point where consecutive fourth powers fill the required interval. -/
def H1 : Prop := ∀ n : ℕ, 300 < n → 1405*n < 1300^4 → ¬8 ∣ n →
  ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
      0 < 3*x + 10*y + 36*z ∧ IsSquare (3*x + 10*y + 36*z)

/-- The remaining arithmetic task is to find a three-square representation
in the two specified residue classes for one eligible fourth power. -/
def H2 : Prop := ∀ n : ℕ, 1300^4 ≤ 1405*n → ¬8 ∣ n →
  ∃ s : ℕ, 0 < s ∧ 1396*n ≤ s^4 ∧ ∃ b c d : ℤ, (s : ℤ)^4 + b^2 + c^2 + d^2 = 1405*n ∧
      (1405 : ℤ) ∣ 10*(s : ℤ)^2 + 3*b - 36*d ∧
      (1405 : ℤ) ∣ 36*(s : ℤ)^2 + 3*c + 10*d

theorem main : H1 → H2 → OMA.R_oeis_a338019_R1.H2 := by
  intro small large n hn eight
  by_cases below : 1405*n < 1300^4
  · exact small n hn below eight
  · obtain ⟨s,hs,lower,rep⟩ := large n (Nat.le_of_not_gt below) eight
    exact ternary_to_four hs lower rep

end OMA.R_oeis_a338019_R1_H2_R2
