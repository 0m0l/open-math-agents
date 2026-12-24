import OMAReductions.R_oeis_a259782_R1
import Mathlib

namespace OMA.R_oeis_a259782_R1_H2_R1

open Matrix

/-- The leading 12283 × 12283 principal Hankel block of the width-nine frontier
transfer sequence modulo three is invertible. It uses only the first 24565
terms of the sequence (indices 0 through 24564). -/
def H1 : Prop :=
  let copies := fun (w p n : ℕ) => Nat.rec w (fun k a => a ||| (a <<< (3*(p <<< k)))) n
  let span := fun (s : ℕ) => (1 <<< (3*s))-1
  let mask := fun (i : ℕ) => let s := 1 <<< i; copies ((span s) <<< (3*s)) (2*s) (18-(i+1))
  let full := span 262144
  let ones := copies 1 1 18
  let swaps := (List.range 17).reverse.map fun i =>
    let a := mask i; let b := mask (i+1)
    (full ^^^ (a ^^^ b), a &&& (full ^^^ b), b &&& (full ^^^ a), 1 <<< i)
  let flips := [0,9].map fun i => (full ^^^ mask i, mask i, 1 <<< i)
  let move := fun i j => (mask i &&& mask j, (1 <<< i)+(1 <<< j))
  let moves := (List.range 8).map (fun i => move (i+1) 9) ++ (List.range 8).map (fun i => move (9+i+1) 0)
  let advance := fun (w : ℕ) =>
    let u := swaps.foldl (fun z (a,b,c,s) =>
      (z &&& a) ||| ((z &&& b) <<< (3*s)) ||| ((z &&& c) >>> (3*s))) w
    let v := flips.foldl (fun z (a,b,s) => ((z &&& a) <<< (3*s)) ||| ((z &&& b) >>> (3*s))) u
    moves.foldl (fun z (m,s) => let q := z + ((z &&& m) >>> (3*s))
                                q - 3*(((q+ones) &&& (ones <<< 2)) >>> 2)) v
  (Matrix.of fun i j : Fin 12283 => ((advance^[i.val+j.val] 1 % 8 : ℕ) : ZMod 3)).det ≠ 0

/-- The 12283 × 12283 Schur complement C - B * A⁻¹ * B of the 24566 × 24566
Hankel matrix modulo three is invertible. -/
def H2 : Prop :=
  let copies := fun (w p n : ℕ) => Nat.rec w (fun k a => a ||| (a <<< (3*(p <<< k)))) n
  let span := fun (s : ℕ) => (1 <<< (3*s))-1
  let mask := fun (i : ℕ) => let s := 1 <<< i; copies ((span s) <<< (3*s)) (2*s) (18-(i+1))
  let full := span 262144
  let ones := copies 1 1 18
  let swaps := (List.range 17).reverse.map fun i =>
    let a := mask i; let b := mask (i+1)
    (full ^^^ (a ^^^ b), a &&& (full ^^^ b), b &&& (full ^^^ a), 1 <<< i)
  let flips := [0,9].map fun i => (full ^^^ mask i, mask i, 1 <<< i)
  let move := fun i j => (mask i &&& mask j, (1 <<< i)+(1 <<< j))
  let moves := (List.range 8).map (fun i => move (i+1) 9) ++ (List.range 8).map (fun i => move (9+i+1) 0)
  let advance := fun (w : ℕ) =>
    let u := swaps.foldl (fun z (a,b,c,s) =>
      (z &&& a) ||| ((z &&& b) <<< (3*s)) ||| ((z &&& c) >>> (3*s))) w
    let v := flips.foldl (fun z (a,b,s) => ((z &&& a) <<< (3*s)) ||| ((z &&& b) >>> (3*s))) u
    moves.foldl (fun z (m,s) => let q := z + ((z &&& m) >>> (3*s))
                                q - 3*(((q+ones) &&& (ones <<< 2)) >>> 2)) v
  let A : Matrix (Fin 12283) (Fin 12283) (ZMod 3) :=
    Matrix.of fun i j => ((advance^[i.val+j.val] 1 % 8 : ℕ) : ZMod 3)
  let B : Matrix (Fin 12283) (Fin 12283) (ZMod 3) :=
    Matrix.of fun i j => ((advance^[12283+i.val+j.val] 1 % 8 : ℕ) : ZMod 3)
  let C : Matrix (Fin 12283) (Fin 12283) (ZMod 3) :=
    Matrix.of fun i j => ((advance^[2*12283+i.val+j.val] 1 % 8 : ℕ) : ZMod 3)
  (C - B * A⁻¹ * B).det ≠ 0

/-- A 2m × 2m Hankel matrix over a field is nonsingular whenever its leading
m × m principal Hankel block A and the corresponding Schur complement
C - B * A⁻¹ * B are both nonsingular. -/
theorem det_hankel_double_ne_zero {K : Type*} [Field K] (s : ℕ → K) (m : ℕ)
    (h1 : (Matrix.of fun i j : Fin m => s (i.val + j.val)).det ≠ 0)
    (h2 : ((Matrix.of fun i j : Fin m => s (2 * m + i.val + j.val)) -
        (Matrix.of fun i j : Fin m => s (m + i.val + j.val)) *
          (Matrix.of fun i j : Fin m => s (i.val + j.val))⁻¹ *
          (Matrix.of fun i j : Fin m => s (m + i.val + j.val))).det ≠ 0) :
    (Matrix.of fun i j : Fin (m + m) => s (i.val + j.val)).det ≠ 0 := by
  let A : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => s (i.val + j.val)
  let B : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => s (m + i.val + j.val)
  let C : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => s (2 * m + i.val + j.val)
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr h1)
  have heq : Matrix.reindex (finSumFinEquiv (m := m) (n := m)).symm
      (finSumFinEquiv (m := m) (n := m)).symm
      (Matrix.of fun i j : Fin (m + m) => s (i.val + j.val)) =
      Matrix.fromBlocks A B B C := by
    ext (i | i) (j | j) <;>
      simp [A, B, C, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, two_mul, add_assoc, add_left_comm,
        add_comm]
  rw [← Matrix.det_reindex_self (finSumFinEquiv (m := m) (n := m)).symm, heq,
    Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  exact mul_ne_zero h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a259782_R1.H2 := by
  intro h1 h2
  let s : ℕ → ZMod 3 :=
    let copies := fun (w p n : ℕ) => Nat.rec w (fun k a => a ||| (a <<< (3*(p <<< k)))) n
    let span := fun (s : ℕ) => (1 <<< (3*s))-1
    let mask := fun (i : ℕ) => let s := 1 <<< i; copies ((span s) <<< (3*s)) (2*s) (18-(i+1))
    let full := span 262144
    let ones := copies 1 1 18
    let swaps := (List.range 17).reverse.map fun i =>
      let a := mask i; let b := mask (i+1)
      (full ^^^ (a ^^^ b), a &&& (full ^^^ b), b &&& (full ^^^ a), 1 <<< i)
    let flips := [0,9].map fun i => (full ^^^ mask i, mask i, 1 <<< i)
    let move := fun i j => (mask i &&& mask j, (1 <<< i)+(1 <<< j))
    let moves := (List.range 8).map (fun i => move (i+1) 9) ++ (List.range 8).map (fun i => move (9+i+1) 0)
    let advance := fun (w : ℕ) =>
      let u := swaps.foldl (fun z (a,b,c,s) =>
        (z &&& a) ||| ((z &&& b) <<< (3*s)) ||| ((z &&& c) >>> (3*s))) w
      let v := flips.foldl (fun z (a,b,s) => ((z &&& a) <<< (3*s)) ||| ((z &&& b) >>> (3*s))) u
      moves.foldl (fun z (m,s) => let q := z + ((z &&& m) >>> (3*s))
                                  q - 3*(((q+ones) &&& (ones <<< 2)) >>> 2)) v
    fun i => ((advance^[i] 1 % 8 : ℕ) : ZMod 3)
  exact det_hankel_double_ne_zero s 12283 h1 h2

end OMA.R_oeis_a259782_R1_H2_R1
