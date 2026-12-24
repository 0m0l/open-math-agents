import OMAReductions.R_Erdos137_erdos_137_R1_H1_R2
import Mathlib

/-
Credit: @rautej1. For a squarefree radicand d, the Pell norm rewrites the
powerfulness condition as divisibility of the second coordinate by d.
Reducing the coordinate recurrence modulo d, the initial x is a unit
whose square is one. This leaves a linear divisibility test on the index.
-/
namespace PellStride
open Pell

theorem powerful_square_part (d y : ℕ) (hd : Squarefree d) :
    (d * y^2).Powerful ↔ d ∣ y := by
  by_cases hy : y = 0
  · subst y
    simpa using (Nat.Full.zero_right 2)
  constructor
  · intro powerful
    rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hy]
    intro p hp
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨prime, ?_, hy⟩
    by_contra absent
    have hc := (prime.coprime_iff_not_dvd.mpr absent).pow 2 2
    have square := powerful p (Nat.mem_primeFactors.mpr
      ⟨prime, dvd_mul_of_dvd_left divides _, mul_ne_zero hd.ne_zero (pow_ne_zero _ hy)⟩)
    exact (Nat.squarefree_iff_prime_squarefree.mp hd p prime)
      (by simpa [sq] using hc.dvd_of_dvd_mul_right square)
  · intro divides p hp
    obtain ⟨prime, hit, _⟩ := Nat.mem_primeFactors.mp hp
    have py : p ∣ y := (prime.dvd_mul.mp hit).elim (fun h => h.trans divides) prime.dvd_of_dvd_pow
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd py 2) d

-- The two coordinate recurrences generalize the prime-modulus lemmas of @fkirovski to any d.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/03d16c4ff936ae8da7f7981adda1121b5b6d8ee1/proofs/mo-313312.lean#L1633-L1640 (via LTS Wiki)
theorem x_mod (d : ℕ) (a : Solution₁ (d : ℤ)) (n : ℕ) :
    ((a^n).x : ZMod d) = (a.x : ZMod d)^n := by
  induction n with
  | zero => simp only [pow_zero, Solution₁.x_one, Int.cast_one]
  | succ n ih =>
    rw [pow_succ a n, Solution₁.x_mul, Int.cast_add, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, ih]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/03d16c4ff936ae8da7f7981adda1121b5b6d8ee1/proofs/mo-313312.lean#L1643-L1651 (via LTS Wiki)
theorem y_mod (d : ℕ) (a : Solution₁ (d : ℤ)) (n : ℕ) :
    ((a^(n+1)).y : ZMod d) = ((n : ZMod d)+1) * (a.x : ZMod d)^n * (a.y : ZMod d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ a (n+1), Solution₁.y_mul, Int.cast_add, Int.cast_mul, Int.cast_mul,
      ih, x_mod, Nat.cast_add, Nat.cast_one]
    ring

theorem stride (d y k : ℕ) (hd : 0 < d) : d ∣ k*y ↔ d / d.gcd y ∣ k := by
  let g := d.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have dc : d/g * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d y)
  have yc : y/g * g = y := Nat.div_mul_cancel (Nat.gcd_dvd_right d y)
  have cop : (d/g).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd hg
  calc d ∣ k*y ↔ d/g*g ∣ (k*(y/g))*g := by rw [dc,mul_assoc,yc]
       _ ↔ d/g ∣ k*(y/g) := Nat.mul_dvd_mul_iff_right hg
       _ ↔ d/g ∣ k := ⟨cop.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

/-- For any positive radicand, the indices with second Pell coordinate
divisible by the radicand are exactly the multiples of this explicit stride. -/
theorem y_dvd_iff (d : ℕ) (hd : 0 < d) (u : Solution₁ (d : ℤ)) (k : ℕ) :
    d ∣ (u^k).y.natAbs ↔ d / d.gcd u.y.natAbs ∣ k := by
  rw [← stride _ _ _ hd]
  have liftD (z : ℤ) : d ∣ z.natAbs ↔ (d : ℤ) ∣ z :=
    Int.natCast_dvd_natCast.symm.trans Int.dvd_natAbs
  rw [show k*u.y.natAbs = ((k : ℤ)*u.y).natAbs by simp [Int.natAbs_mul], liftD, liftD,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have unit : IsUnit (u.x : ZMod d) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨(u.x : ZMod d), ?_⟩
    have h := congrArg (fun z : ℤ => (z : ZMod d)) u.prop_x
    simpa [sq] using h
  cases k with
  | zero => simp
  | succ n =>
    rw [y_mod, Int.cast_mul, Int.cast_natCast, Nat.cast_succ, mul_right_comm _ ((u.x : ZMod d)^n)]
    exact (unit.pow n).mul_left_eq_zero

end PellStride

open Pell PellStride in
theorem OMA.solution : OMA.R_Erdos137_erdos_137_R1_H1_R2.H2 := by
  intro d u k hd
  have norm (v : Solution₁ (d : ℤ)) : v.x.natAbs^2 - 1 = d * v.y.natAbs^2 := by
    apply Nat.sub_eq_of_eq_add
    exact_mod_cast (show (v.x.natAbs : ℤ)^2 = (d : ℤ) * (v.y.natAbs : ℤ)^2 + 1 by
      rw [Int.natAbs_pow_two, Int.natAbs_pow_two, v.prop_x, add_comm])
  rw [norm, powerful_square_part _ _ hd, y_dvd_iff d hd.ne_zero.bot_lt]
