import OMAStatements.S_oeis_a279030

/-!
# The left half-axis in Rule 129

For the conjectures of Colin Barker in https://oeis.org/A279030, Robert
Price's observation window reads the half-axis from its left endpoint to
the origin. Mario C. Enriquez related the digits to A000975, and N. J. A.
Sloane pointed out the bisection A002450.

Two Rule 129 steps on a doubled lattice induce the Ulam-Warburton growth
rule, discussed by Applegate, Pol and Sloane in §6 of arXiv:1004.3036.
We verify this for arbitrary starting configurations on that sublattice.
The coarse process advances one site along the axis per step. The resulting
alternating binary weights give the closed form, recurrence, and series.
-/

open OMA.S_oeis_a279030 Finset PowerSeries

namespace Axis129

abbrev Grid := ℤ → ℤ → Bool

variable (f : Grid) (x y : ℤ)

def inflate := if x%2=0 ∧ y%2=0 then f (x/2) (y/2) else false
def step := (129 : ℕ).testBit ((f x y).toNat + 2 * ((f (x+1) y).toNat +
  (f (x-1) y).toNat + (f x (y+1)).toNat + (f x (y-1)).toNat))
def grow := f x y || decide ((f (x+1) y).toNat + (f (x-1) y).toNat +
  (f x (y+1)).toNat + (f x (y-1)).toNat = 1)

def coarse : ℕ → Grid
  | 0 => cell 129 0
  | t+1 => grow (coarse t)

theorem even_even : inflate f (2*x) (2*y) = f x y := by simp [inflate]
theorem odd_x : inflate f (2*x+1) y = false := by simp [inflate]
theorem odd_y : inflate f x (2*y+1) = false := by simp [inflate]

theorem prior : 2*x-1=2*(x-1)+1 := by omega
theorem next : 2*x+1+1=2*(x+1) := by omega

theorem stepEE : step (inflate f) (2*x) (2*y) = !(f x y) := by
  simp only [step, prior, odd_x, odd_y, even_even]
  cases f x y <;> decide

theorem stepOE : step (inflate f) (2*x+1) (2*y) = !(f x y || f (x+1) y) := by
  simp only [step, next, add_sub_cancel_right, prior, odd_x, even_even]
  cases f x y <;> cases f (x+1) y <;> decide

theorem stepEO : step (inflate f) (2*x) (2*y+1) = !(f x y || f x (y+1)) := by
  simp only [step, next, add_sub_cancel_right, prior, odd_y, even_even]
  cases f x y <;> cases f x (y+1) <;> decide

theorem stepOO : step (inflate f) (2*x+1) (2*y+1) = true := by
  simp only [step, odd_x, odd_y]
  decide

theorem double_step : step (step (inflate f)) = inflate (grow f) := by
  funext x y
  rcases Int.even_or_odd' x with ⟨x,rfl|rfl⟩ <;> rcases Int.even_or_odd' y with ⟨y,rfl|rfl⟩ <;>
    rw [step] <;>
    simp only [next, add_sub_cancel_right, prior, sub_add_cancel, even_even, odd_x, odd_y, stepEE, stepOE, stepEO, stepOO, grow] <;>
    cases f x y <;> cases f (x+1) y <;> cases f (x-1) y <;> cases f x (y+1) <;> cases f x (y-1) <;>
    cases f (x+1) (y+1) <;> decide

theorem outside (t : ℕ) (h : t < x.natAbs + y.natAbs) : coarse t x y = false := by
  induction t generalizing x y with
  | zero => exact decide_eq_false (by omega)
  | succ t ih => simp (disch := omega) [coarse, grow, ih]

theorem axis (t : ℕ) (hl : -(t:ℤ) ≤ x) (hr : x ≤ 0) : coarse t x 0 = true := by
  induction t generalizing x with
  | zero => exact decide_eq_true (by omega)
  | succ t ih =>
    by_cases hi : -(t:ℤ) ≤ x <;> simp (disch := omega) [coarse, grow, ih, outside]

theorem tick (t : ℕ) : cell 129 (t+1) = step (cell 129 t) := rfl

theorem phase (h : ℕ) : cell 129 (2*h) = inflate (coarse h) := by
  induction h with
  | zero =>
    funext x y
    simp only [coarse, inflate, cell]
    split_ifs <;> simp only [decide_eq_decide, decide_eq_false_iff_not] <;> omega
  | succ h ih => rw [Nat.mul_succ, tick, tick, ih, double_step]; rfl

theorem even_bits (h k : ℕ) (hk : k≤2*h) :
    cell 129 (2*h) ((k:ℤ)-(2*h:ℕ)) 0 = decide (k%2=0) := by
  rw [phase, inflate]
  split_ifs
  · simp [show k%2=0 by omega]
    exact axis _ _ (by omega) (by omega)
  · simp; omega

theorem odd_bits (h k : ℕ) (hk : k≤2*h+1) :
    cell 129 (2*h+1) ((k:ℤ)-(2*h+1:ℕ)) 0 = false := by
  rw [tick, phase]
  obtain ⟨x,e|e⟩ := Int.even_or_odd' ((k:ℤ)-(2*h+1:ℕ)) <;> rw [e]
  · simpa (disch := omega) [axis] using stepEE (coarse h) x 0
  · simpa (disch := omega) [axis] using stepOE (coarse h) x 0

def weight (k : ℕ) : ℤ := if k%2=0 then 2^k else 0

theorem geometric (h : ℕ) : 3 * (∑ k ∈ range (2*h+1), weight k) + 1 = 2^(2+2*h) := by
  induction h with
  | zero => norm_num [weight]
  | succ h ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ]
    simp (disch := omega) [weight, pow_succ, ← Nat.add_assoc] at *
    ring_nf at *
    linarith

theorem even_value (h : ℕ) : (a (2*h) : ℚ) = ((2:ℚ)^(2+2*h)-1)/3 := by
  have hs : a (2*h) = ∑ k ∈ range (2*h+1), weight k := by
    rw [a, ←sum_range_reflect weight (2*h+1)]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [even_bits h k (by omega)]
    simp [weight, show (2*h-k)%2=0 ↔ k%2=0 by omega]
  have z := geometric h
  rw [←hs] at z
  have q : 3 * (a (2*h):ℚ) + 1 = 2^(2+2*h) := by exact_mod_cast z
  linarith

def value (n : ℕ) : ℚ := if n%2=0 then ((2:ℚ)^(2+n)-1)/3 else 0

theorem axis_value (n : ℕ) : (a n : ℚ) = value n := by
  rcases Nat.even_or_odd' n with ⟨h,rfl|rfl⟩
  · simp [value, even_value]
  · simp (disch := omega) only [value, if_neg]
    suffices a (2*h+1) = 0 by exact_mod_cast this
    rw [a]
    apply sum_eq_zero
    intro k hk
    rw [odd_bits h k (by have := mem_range.mp hk; omega)]
    simp

theorem rec_value (n : ℕ) (hn : 4≤n) :
    value n = 5*value (n-2)-4*value (n-4) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  rw [show k+4-2=k+2 by omega, show k+4-4=k by omega]
  by_cases he : k%2=0 <;> simp (disch := omega) only [value, if_pos, if_neg] <;> ring_nf

end Axis129
open Axis129

theorem OMA.solution : type_of% @OMA.S_oeis_a279030.main := by
  simp only [axis_value]
  refine ⟨?_, rec_value, ?_⟩
  · intro n
    rcases Nat.even_or_odd n with h|h
    · simp [value, h.neg_one_pow, Nat.even_iff.mp h]; ring
    · simp [value, h.neg_one_pow, Nat.odd_iff.mp h]
  · let g := PowerSeries.mk value
    change g * _ = 1
    rw [show g*((1-X)*(1+X)*(1-2*X)*(1+2*X)) = g - C 5*(g*X^2) + C 4*(g*X^4) by simp only [map_ofNat]; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, g, coeff_mk]
    by_cases h : n<4
    · interval_cases n <;> norm_num [value]
    · simp (disch := omega) only [if_pos, if_neg]
      linarith only [rec_value n (by omega)]
