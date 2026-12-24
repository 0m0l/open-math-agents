import OMAStatements.S_mo_498971
import Mathlib

/-!
Credit: @bigdegenenergy.

Split at the first composite Wagstaff number with an odd prime index. The bounded
case includes that composite and all eight earlier prime-index cases. To certify
it, compute adjacent Chebyshev values by reading the binary digits of the index,
working in the residue ring throughout. For the composite at index 29, it is
enough to check that the Chebyshev value is nonzero modulo 59.
-/

namespace OMA.R_mo_498971_R3

/-- The finite range, including the first composite at an odd prime index. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≤ 29 →
    (((2 ^ p + 1) / 3).Prime ↔
      (((2 ^ p + 1) / 3 : ℕ) : ℤ) ∣
        (Polynomial.Chebyshev.T ℤ (((2 ^ (p - 2) + 1) / 3 : ℕ) : ℤ)).eval 3)

/-- The complementary range; neither direction in this range is used in the finite check. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 29 < p →
    (((2 ^ p + 1) / 3).Prime ↔
      (((2 ^ p + 1) / 3 : ℕ) : ℤ) ∣
        (Polynomial.Chebyshev.T ℤ (((2 ^ (p - 2) + 1) / 3 : ℕ) : ℤ)).eval 3)

open Polynomial Polynomial.Chebyshev

private theorem eval_product {R : Type*} [CommRing R] (x : R) (m n : ℤ) :
    2 * (T R m).eval x * (T R n).eval x =
      (T R (m + n)).eval x + (T R (m - n)).eval x := by
  simpa only [eval_mul, eval_add, eval_ofNat] using
    congrArg (Polynomial.eval x) (T_mul_T R m n)

private theorem eval_even {R : Type*} [CommRing R] (x : R) (n : ℤ) :
    (T R (2 * n)).eval x = 2 * (T R n).eval x * (T R n).eval x - 1 := by
  have h := eval_product x n n
  rw [← two_mul, sub_self, T_zero, eval_one] at h
  linear_combination -h

private theorem eval_odd {R : Type*} [CommRing R] (x : R) (n : ℤ) :
    (T R (2 * n + 1)).eval x = 2 * (T R n).eval x * (T R (n + 1)).eval x - x := by
  have h := eval_product x (n + 1) n
  rw [show n + 1 + n = 2 * n + 1 by ring, show n + 1 - n = 1 by ring,
    T_one, eval_X] at h
  linear_combination -h

private theorem binary_eval {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ((T R (n : ℤ)).eval x, (T R ((n : ℤ) + 1)).eval x) =
      Nat.binaryRec (motive := fun _ => R × R) (1, x)
        (fun b _ ab =>
          if b then
            (2 * ab.1 * ab.2 - x, 2 * ab.2 * ab.2 - 1)
          else
            (2 * ab.1 * ab.1 - 1, 2 * ab.1 * ab.2 - x)) n := by
  induction n using Nat.binaryRec' with
  | zero => simp only [Nat.binaryRec_zero, Nat.cast_zero, zero_add, T_zero, T_one,
      eval_one, eval_X]
  | bit b n hb ih =>
      rw [Nat.binaryRec_eq b n (Or.inr hb), ← ih]
      cases b
      · simp only [Nat.bit_false_apply, Nat.cast_mul, Nat.cast_ofNat, Bool.false_eq_true,
          if_false, eval_even, eval_odd]
      · simp only [Nat.bit_true_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, if_true, eval_odd]
        rw [show (2 * (n : ℤ) + 1 + 1) = 2 * ((n : ℤ) + 1) by ring, eval_even]

private theorem dvd_iff_eval_zmod (m n : ℕ) :
    (m : ℤ) ∣ (T ℤ (n : ℤ)).eval 3 ↔ (T (ZMod m) (n : ℤ)).eval 3 = 0 := by
  let f : ℤ →+* ZMod m := Int.castRingHom (ZMod m)
  have h := Polynomial.eval_map_apply (p := T ℤ (n : ℤ)) f (3 : ℤ)
  rw [map_T, map_ofNat] at h
  change (T (ZMod m) (n : ℤ)).eval 3 =
    (↑((T ℤ (n : ℤ)).eval 3) : ZMod m) at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h]

private theorem first_binary_eval (m n : ℕ) :
    (T (ZMod m) (n : ℤ)).eval 3 =
      (Nat.binaryRec (motive := fun _ => ZMod m × ZMod m) (1, 3)
        (fun b _ ab =>
          if b then
            (2 * ab.1 * ab.2 - 3, 2 * ab.2 * ab.2 - 1)
          else
            (2 * ab.1 * ab.1 - 1, 2 * ab.1 * ab.2 - 3)) n).1 :=
  congrArg Prod.fst (binary_eval 3 n)

private theorem bounded_indices (p : ℕ) (hp : p.Prime) (ho : Odd p) (hb : p ≤ 29) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
  have hlo := hp.two_le
  obtain ⟨i, hi⟩ := ho
  interval_cases p <;> first | omega | norm_num at hp

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounded_check : H1 := by
  intro p hp ho hb
  rcases bounded_indices p hp ho hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv]
  all_goals try
    rw [iff_true_intro (by norm_num : Nat.Prime _), true_iff, dvd_iff_eval_zmod,
      first_binary_eval]
    decide
  have hnot : ¬ Nat.Prime 178956971 := by
    intro h
    exact (Nat.prime_def_lt'.mp h).2 59 (by decide) (by decide) (by decide)
  rw [iff_false_intro hnot, false_iff]
  intro hd
  have h59 : (59 : ℤ) ∣ (T ℤ (44739243 : ℤ)).eval 3 :=
    (show (59 : ℤ) ∣ (178956971 : ℤ) by norm_num).trans hd
  have hz := (dvd_iff_eval_zmod 59 44739243).mp h59
  have hval : (T (ZMod 59) ((44739243 : ℕ) : ℤ)).eval 3 = 40 := by
    rw [first_binary_eval]
    decide
  rw [hval] at hz
  exact (by decide : (40 : ZMod 59) ≠ 0) hz

/-- The two index ranges exhaust all odd prime indices. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_498971.main := by
  intro hsmall hlarge p hp ho
  by_cases h : p ≤ 29
  · exact hsmall p hp ho h
  · exact hlarge p hp ho (Nat.lt_of_not_ge h)

end OMA.R_mo_498971_R3
