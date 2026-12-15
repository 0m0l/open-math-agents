/-
SPDX-License-Identifier: Apache-2.0
Lean statement by @max-otc, based on OEIS A328029.
Disproof and order-10 certificate by @xor2k (Michael), from
lefttosolve2/open-math-agents PR #125230.
Source head: c14d7ab1959d48f1e3cb7019400df45d978e0c80.
-/
import OMAStatements.S_oeis_a328029
import Mathlib

/-!
# Disproof of OEIS A328029

We refute `OMA.S_oeis_a328029.main` at `n = 10`.

1. We exhibit an explicit `10 × 10` Latin square `L_mat` with entries in `1..10` and prove
   `L_mat.det = 36860608125` via an exact integer LU certificate `A_mat * L_mat = U_mat`,
   giving `36860608125 ∈ latinDets 10`.
2. For any `10 × 10` circulant matrix `circ10 c`, we block-diagonalize over `ℤ` into two
   `5 × 5` circulants `circ5 (sVec c)` and `circ5 (tVec c)` via an invertible block matrix
   `P_sum` with `P_sum * P_sumᵀ = 2 • 1`, yielding
   `(circ10 c).det = (circ5 (sVec c)).det * (circ5 (tVec c)).det`.
3. For any `x : Fin 5 → ℤ`, we prove the exact polynomial identity
   `16 * (circ5 x).det = sum5 x * ((5 * sq5 x - (sum5 x)^2)^2 - 20 * (q1 x - q2 x)^2)`
   by `1 × 1` + `4 × 4` block-diagonalization over `ℤ`, and express the quadratic-difference
   factor as a sum of squares over `ℤ` to show it is `≥ 0`.
4. For any permutation `p : Equiv.Perm (Fin 10)`, cyclic column-shifting puts `1` in position `0`
   without changing `|(circ 10 p).det|`. Finite arithmetic pruning eliminates all cases except
   `|sum5 t| = 9` and `sq5 s ∈ {677, 679, 681}`, and a verified finite depth-5 search over the
   945 canonical pairings of `{1..10}` (of which only 56 satisfy `sq5 s ∈ {677, 679, 681}`) shows
   `(circ 10 p).det < 36860608125` for all `p`.
-/

namespace OMA.A328029Disproof

open OMA.S_oeis_a328029
open scoped Matrix

/-! ## Section 1: Explicit 10×10 Latin square with determinant 36,860,608,125 -/

private def L_fn (i j : Fin 10) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 2 | 1 => 1 | 2 => 6 | 3 => 10 | 4 => 3 | 5 => 5 | 6 => 4 | 7 => 7 | 8 => 8 | 9 => 9 | _ => 0
  | 1 => match j.val with | 0 => 8 | 1 => 6 | 2 => 3 | 3 => 7 | 4 => 4 | 5 => 2 | 6 => 9 | 7 => 5 | 8 => 10 | 9 => 1 | _ => 0
  | 2 => match j.val with | 0 => 1 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 9 | 5 => 8 | 6 => 10 | 7 => 2 | 8 => 6 | 9 => 7 | _ => 0
  | 3 => match j.val with | 0 => 3 | 1 => 9 | 2 => 1 | 3 => 8 | 4 => 7 | 5 => 6 | 6 => 5 | 7 => 10 | 8 => 2 | 9 => 4 | _ => 0
  | 4 => match j.val with | 0 => 5 | 1 => 8 | 2 => 10 | 3 => 9 | 4 => 6 | 5 => 7 | 6 => 3 | 7 => 1 | 8 => 4 | 9 => 2 | _ => 0
  | 5 => match j.val with | 0 => 4 | 1 => 10 | 2 => 7 | 3 => 1 | 4 => 5 | 5 => 3 | 6 => 2 | 7 => 6 | 8 => 9 | 9 => 8 | _ => 0
  | 6 => match j.val with | 0 => 7 | 1 => 2 | 2 => 9 | 3 => 4 | 4 => 10 | 5 => 1 | 6 => 6 | 7 => 8 | 8 => 3 | 9 => 5 | _ => 0
  | 7 => match j.val with | 0 => 6 | 1 => 4 | 2 => 8 | 3 => 2 | 4 => 1 | 5 => 10 | 6 => 7 | 7 => 9 | 8 => 5 | 9 => 3 | _ => 0
  | 8 => match j.val with | 0 => 9 | 1 => 7 | 2 => 5 | 3 => 6 | 4 => 2 | 5 => 4 | 6 => 8 | 7 => 3 | 8 => 1 | 9 => 10 | _ => 0
  | 9 => match j.val with | 0 => 10 | 1 => 3 | 2 => 2 | 3 => 5 | 4 => 8 | 5 => 9 | 6 => 1 | 7 => 4 | 8 => 7 | 9 => 6 | _ => 0
  | _ => 0

private def A_fn (i j : Fin 10) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | _ => 0
  | 1 => match j.val with | 0 => -4 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | _ => 0
  | 2 => match j.val with | 0 => 34 | 1 => -9 | 2 => 4 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | _ => 0
  | 3 => match j.val with | 0 => 200 | 1 => -87 | 2 => -283 | 3 => 193 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | _ => 0
  | 4 => match j.val with | 0 => -403 | 1 => -487 | 2 => -1740 | 3 => 409 | 4 => 1043 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | _ => 0
  | 5 => match j.val with | 0 => 3675 | 1 => 399 | 2 => 12 | 3 => -209 | 4 => -4571 | 5 => 3232 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | _ => 0
  | 6 => match j.val with | 0 => -39197 | 1 => -11897 | 2 => -10815 | 3 => 11028 | 4 => 47378 | 5 => -32648 | 6 => 6429 | 7 => 0 | 8 => 0 | 9 => 0 | _ => 0
  | 7 => match j.val with | 0 => 1204136 | 1 => -508264 | 2 => -545877 | 3 => 714051 | 4 => -1750499 | 5 => 983738 | 6 => 351657 | 7 => 402918 | 8 => 0 | 9 => 0 | _ => 0
  | 8 => match j.val with | 0 => 105466 | 1 => -393906 | 2 => 45526 | 3 => 51733 | 4 => -146542 | 5 => 21830 | 6 => 55302 | 7 => -114751 | 8 => 409597 | 9 => 0 | _ => 0
  | 9 => match j.val with | 0 => 5220454 | 1 => -6092186 | 2 => 1996274 | 3 => -1731521 | 4 => -5013646 | 5 => 3835994 | 6 => -707266 | 7 => -3522221 | 8 => 7208519 | 9 => 1242664 | _ => 0
  | _ => 0

private def U_fn (i j : Fin 10) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 2 | 1 => 1 | 2 => 6 | 3 => 10 | 4 => 3 | 5 => 5 | 6 => 4 | 7 => 7 | 8 => 8 | 9 => 9 | _ => 0
  | 1 => match j.val with | 0 => 0 | 1 => 2 | 2 => -21 | 3 => -33 | 4 => -8 | 5 => -18 | 6 => -7 | 7 => -23 | 8 => -22 | 9 => -35 | _ => 0
  | 2 => match j.val with | 0 => 0 | 1 => 0 | 2 => 193 | 3 => 289 | 4 => 102 | 5 => 184 | 6 => 95 | 7 => 201 | 8 => 206 | 9 => 325 | _ => 0
  | 3 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 2086 | 4 => -944 | 5 => -280 | 6 => -1848 | 7 => 2329 | 8 => -582 | 9 => 504 | _ => 0
  | 4 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => -9696 | 5 => -7154 | 6 => -18221 | 7 => -3603 | 8 => -13544 | 9 => -12572 | _ => 0
  | 5 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => -4286 | 6 => 10117 | 7 => 40475 | 8 => 43848 | 9 => 49436 | _ => 0
  | 6 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => -201459 | 7 => -342292 | 8 => -560413 | 9 => -530546 | _ => 0
  | 7 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 22527835 | 8 => 7624495 | 9 => 16699970 | _ => 0
  | 8 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => -3106660 | 9 => 4990685 | _ => 0
  | 9 => match j.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 134038575 | _ => 0
  | _ => 0

private def L_mat : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of L_fn
private def A_mat : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of A_fn
private def U_mat : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of U_fn

private lemma L_mem : ∀ i j : Fin 10, L_mat i j ∈ Finset.Icc (1 : ℤ) 10 := by
  intro i j
  rw [Finset.mem_Icc]
  have h : ∀ i j : Fin 10, (1 : ℤ) ≤ L_fn i j ∧ L_fn i j ≤ 10 := by decide
  exact h i j

private lemma L_row_inj : ∀ i : Fin 10, Function.Injective (L_mat i) := by
  have h : ∀ i a b : Fin 10, L_fn i a = L_fn i b → a = b := by decide
  exact h

private lemma L_col_inj : ∀ j : Fin 10, Function.Injective (fun i => L_mat i j) := by
  have h : ∀ j a b : Fin 10, L_fn a j = L_fn b j → a = b := by decide
  exact h

private lemma A_lower : A_mat.IsLowerTriangular := by
  intro i j h
  have hlt : i < j := h
  have hdec : ∀ i j : Fin 10, i < j → A_fn i j = 0 := by decide
  exact hdec i j hlt

private lemma U_upper : U_mat.IsUpperTriangular := by
  intro i j h
  have hlt : j < i := h
  have hdec : ∀ i j : Fin 10, j < i → U_fn i j = 0 := by decide
  exact hdec i j hlt

private lemma A_mul_L : A_mat * L_mat = U_mat := by
  ext i j
  simp only [Matrix.mul_apply, A_mat, L_mat, U_mat, Matrix.of_apply]
  have h : ∀ i j : Fin 10, ∑ k : Fin 10, A_fn i k * L_fn k j = U_fn i j := by decide
  exact h i j

private lemma L_det : L_mat.det = 36860608125 := by
  have hmul : A_mat.det * L_mat.det = U_mat.det := by
    rw [← Matrix.det_mul, A_mul_L]
  have hA : A_mat.det = 3431180303947470018338292713472 := by
    rw [Matrix.det_of_isLowerTriangular A_mat A_lower]
    have h : ∏ i : Fin 10, A_fn i i = 3431180303947470018338292713472 := by decide
    exact h
  have hU : U_mat.det = 126475392590026082931154371392834300160000 := by
    rw [Matrix.det_of_isUpperTriangular U_upper]
    have h : ∏ i : Fin 10, U_fn i i = 126475392590026082931154371392834300160000 := by decide
    exact h
  rw [hA, hU] at hmul
  omega

theorem target_mem_latinDets : (36860608125 : ℤ) ∈ latinDets 10 :=
  ⟨L_mat, L_mem, L_row_inj, L_col_inj, L_det⟩

/-! ## Section 2: Block-diagonalization of 10×10 circulant matrices over `ℤ` -/

private def circ10 (c : Fin 10 → ℤ) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => c (j - i)

private def circ5 (x : Fin 5 → ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => x (j - i)

private def sVec (c : Fin 10 → ℤ) : Fin 5 → ℤ :=
  fun r => c (Fin.castAdd 5 r) + c (Fin.natAdd 5 r)

private def sgn5 (r : Fin 5) : ℤ :=
  if r.val % 2 = 0 then 1 else -1

private def tVec (c : Fin 10 → ℤ) : Fin 5 → ℤ :=
  fun r => sgn5 r * (c (Fin.castAdd 5 r) - c (Fin.natAdd 5 r))

private def D5 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.diagonal sgn5

private lemma D5_mul_D5 : D5 * D5 = 1 := by
  ext i j
  simp only [D5, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    have hsq : ∀ r : Fin 5, sgn5 r * sgn5 r = 1 := by decide
    exact hsq i
  · rfl

private lemma D5_transpose : D5ᵀ = D5 := by
  simp [D5]

private def P_sum : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ :=
  Matrix.fromBlocks 1 1 D5 (-D5)

private lemma P_sum_det_ne_zero : P_sum.det ≠ 0 := by
  have hprod : P_sum * P_sumᵀ =
      Matrix.fromBlocks ((2 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ)) 0 0 ((2 : ℤ) • 1) := by
    simp [P_sum, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      D5_transpose, D5_mul_D5, two_smul]
  have hdet : P_sum.det * P_sum.det = 1024 := by
    have h1 := congr_arg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_smul, Matrix.det_one] at h1
    simpa using h1
  intro h0
  rw [h0] at hdet
  omega

private lemma fin10_sub_natAdd_castAdd (i j : Fin 5) :
    Fin.castAdd 5 j - Fin.natAdd 5 i = Fin.natAdd 5 j - Fin.castAdd 5 i := by
  revert i j; decide

private lemma fin10_sub_natAdd_natAdd (i j : Fin 5) :
    Fin.natAdd 5 j - Fin.natAdd 5 i = Fin.castAdd 5 j - Fin.castAdd 5 i := by
  revert i j; decide

private lemma fin10_sub_cases (i j : Fin 5) :
    (Fin.castAdd 5 j - Fin.castAdd 5 i = Fin.castAdd 5 (j - i) ∧
     Fin.natAdd 5 j - Fin.castAdd 5 i = Fin.natAdd 5 (j - i) ∧
     sgn5 i * sgn5 j = sgn5 (j - i)) ∨
    (Fin.castAdd 5 j - Fin.castAdd 5 i = Fin.natAdd 5 (j - i) ∧
     Fin.natAdd 5 j - Fin.castAdd 5 i = Fin.castAdd 5 (j - i) ∧
     sgn5 i * sgn5 j = -sgn5 (j - i)) := by
  revert i j; decide

private lemma det_circ10 (c : Fin 10 → ℤ) :
    (circ10 c).det = (circ5 (sVec c)).det * (circ5 (tVec c)).det := by
  let C0 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => c (Fin.castAdd 5 j - Fin.castAdd 5 i)
  let C1 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => c (Fin.natAdd 5 j - Fin.castAdd 5 i)
  let e : Fin 5 ⊕ Fin 5 ≃ Fin 10 := finSumFinEquiv
  have hel : ∀ r : Fin 5, e (Sum.inl r) = Fin.castAdd 5 r := by decide
  have her : ∀ r : Fin 5, e (Sum.inr r) = Fin.natAdd 5 r := by decide
  let C_sum : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ :=
    Matrix.reindex e.symm e.symm (circ10 c)
  have hC_sum : C_sum = Matrix.fromBlocks C0 C1 C1 C0 := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp only [C_sum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        hel, circ10, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, C0]
    · simp only [C_sum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        hel, her, circ10, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, C1]
    · simp only [C_sum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        hel, her, circ10, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, C1,
        fin10_sub_natAdd_castAdd]
    · simp only [C_sum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        her, circ10, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, C0,
        fin10_sub_natAdd_natAdd]
  have hC01 : C0 + C1 = circ5 (sVec c) := by
    ext i j
    simp only [Matrix.add_apply, C0, C1, circ5, sVec, Matrix.of_apply]
    rcases fin10_sub_cases i j with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  have hDC01 : D5 * (C0 - C1) * D5 = circ5 (tVec c) := by
    ext i j
    simp only [D5, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
      C0, C1, circ5, tVec, Matrix.of_apply]
    rcases fin10_sub_cases i j with ⟨h1, h2, hs⟩ | ⟨h1, h2, hs⟩
    · rw [h1, h2]; calc
        sgn5 i * (c (Fin.castAdd 5 (j - i)) - c (Fin.natAdd 5 (j - i))) * sgn5 j
            = (sgn5 i * sgn5 j) * (c (Fin.castAdd 5 (j - i)) - c (Fin.natAdd 5 (j - i))) := by ring
        _ = sgn5 (j - i) * (c (Fin.castAdd 5 (j - i)) - c (Fin.natAdd 5 (j - i))) := by rw [hs]
    · rw [h1, h2]; calc
        sgn5 i * (c (Fin.natAdd 5 (j - i)) - c (Fin.castAdd 5 (j - i))) * sgn5 j
            = -(sgn5 i * sgn5 j) * (c (Fin.castAdd 5 (j - i)) - c (Fin.natAdd 5 (j - i))) := by ring
        _ = sgn5 (j - i) * (c (Fin.castAdd 5 (j - i)) - c (Fin.natAdd 5 (j - i))) := by
              rw [hs, neg_neg]
  have hconj : P_sum * C_sum =
      Matrix.fromBlocks (circ5 (sVec c)) 0 0 (circ5 (tVec c)) * P_sum := by
    rw [hC_sum, ← hC01, ← hDC01]
    simp only [P_sum, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_zero]
    congr 1
    · rw [add_comm]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, D5_mul_D5, Matrix.mul_one, Matrix.mul_sub,
        sub_eq_add_neg]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, D5_mul_D5, Matrix.mul_one, Matrix.mul_sub,
        neg_sub, sub_eq_add_neg]
  have hdet := congr_arg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂] at hdet
  have hre : C_sum.det = (circ10 c).det := by
    dsimp only [C_sum]
    exact Matrix.det_reindex_self e.symm (circ10 c)
  rw [hre] at hdet
  have hmul : P_sum.det * (circ10 c).det =
      P_sum.det * ((circ5 (sVec c)).det * (circ5 (tVec c)).det) := by
    linarith
  exact mul_left_cancel₀ P_sum_det_ne_zero hmul

/-! ## Section 3: Exact 5×5 circulant determinant identity and sum-of-squares positivity -/

private def sum5 (x : Fin 5 → ℤ) : ℤ :=
  x 0 + x 1 + x 2 + x 3 + x 4

private def sq5 (x : Fin 5 → ℤ) : ℤ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2

private def q1 (x : Fin 5 → ℤ) : ℤ :=
  x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0

private def q2 (x : Fin 5 → ℤ) : ℤ :=
  x 0 * x 2 + x 1 * x 3 + x 2 * x 4 + x 3 * x 0 + x 4 * x 1

private def circ5Factor (x : Fin 5 → ℤ) : ℤ :=
  (5 * sq5 x - (sum5 x) ^ 2) ^ 2 - 20 * (q1 x - q2 x) ^ 2

private def Q5 : Matrix (Fin 5) (Fin 5) ℤ := !![
  1, 1, 1, 1, 1;
  1, -1, 0, 0, 0;
  0, 1, -1, 0, 0;
  0, 0, 1, -1, 0;
  0, 0, 0, 1, -1
]

private lemma Q5_det_ne_zero : Q5.det ≠ 0 := by
  let R5 : Matrix (Fin 5) (Fin 5) ℤ := !![
    1, 4, 3, 2, 1;
    1, -1, 3, 2, 1;
    1, -1, -2, 2, 1;
    1, -1, -2, -3, 1;
    1, -1, -2, -3, -4
  ]
  have hQR : Q5 * R5 = (5 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hd := congr_arg Matrix.det hQR
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one] at hd
  intro h0
  rw [h0] at hd
  norm_num at hd

private lemma det_fin_four_explicit (M : Matrix (Fin 4) (Fin 4) ℤ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have h10 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
  have h11 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
  have h12 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have sa00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have sa01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have sa02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have sa10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have sa11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have sa12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have sa20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have sa21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have sa22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have sa30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have sa31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have sa32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  simp only [h10, h11, h12, sa00, sa01, sa02, sa10, sa11, sa12, sa20, sa21, sa22, sa30, sa31, sa32]
  norm_num; ring

private lemma det_circ5_M4_poly (x0 x1 x2 x3 x4 : ℤ) :
    16 *
      ((x0 - x4) * ((x0 - x3) * (x0 - x2) * (x0 - x1) - (x0 - x3) * (x1 - x2) * (x4 - x1) -
                    (x1 - x3) * (x4 - x2) * (x0 - x1) + (x1 - x3) * (x1 - x2) * (x3 - x1) +
                    (x2 - x3) * (x4 - x2) * (x4 - x1) - (x2 - x3) * (x0 - x2) * (x3 - x1)) -
       (x1 - x4) * ((x4 - x3) * (x0 - x2) * (x0 - x1) - (x4 - x3) * (x1 - x2) * (x4 - x1) -
                    (x1 - x3) * (x3 - x2) * (x0 - x1) + (x1 - x3) * (x1 - x2) * (x2 - x1) +
                    (x2 - x3) * (x3 - x2) * (x4 - x1) - (x2 - x3) * (x0 - x2) * (x2 - x1)) +
       (x2 - x4) * ((x4 - x3) * (x4 - x2) * (x0 - x1) - (x4 - x3) * (x1 - x2) * (x3 - x1) -
                    (x0 - x3) * (x3 - x2) * (x0 - x1) + (x0 - x3) * (x1 - x2) * (x2 - x1) +
                    (x2 - x3) * (x3 - x2) * (x3 - x1) - (x2 - x3) * (x4 - x2) * (x2 - x1)) -
       (x3 - x4) * ((x4 - x3) * (x4 - x2) * (x4 - x1) - (x4 - x3) * (x0 - x2) * (x3 - x1) -
                    (x0 - x3) * (x3 - x2) * (x4 - x1) + (x0 - x3) * (x0 - x2) * (x2 - x1) +
                    (x1 - x3) * (x3 - x2) * (x3 - x1) - (x1 - x3) * (x4 - x2) * (x2 - x1))) =
      (5 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) -
        (x0 + x1 + x2 + x3 + x4) ^ 2) ^ 2 -
       20 * ((x0 * x1 + x1 * x2 + x2 * x3 + x3 * x4 + x4 * x0) -
             (x0 * x2 + x1 * x3 + x2 * x4 + x3 * x0 + x4 * x1)) ^ 2 := by
  ring

private lemma det_circ5 (x : Fin 5 → ℤ) :
    16 * (circ5 x).det = sum5 x * circ5Factor x := by
  let M4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => x 0 - x 4 | 0, 1 => x 1 - x 4 | 0, 2 => x 2 - x 4 | 0, 3 => x 3 - x 4
    | 1, 0 => x 4 - x 3 | 1, 1 => x 0 - x 3 | 1, 2 => x 1 - x 3 | 1, 3 => x 2 - x 3
    | 2, 0 => x 3 - x 2 | 2, 1 => x 4 - x 2 | 2, 2 => x 0 - x 2 | 2, 3 => x 1 - x 2
    | 3, 0 => x 2 - x 1 | 3, 1 => x 3 - x 1 | 3, 2 => x 4 - x 1 | 3, 3 => x 0 - x 1
    | _, _ => 0
  let B5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => x 0 + x 1 + x 2 + x 3 + x 4
    | 1, 1 => x 0 - x 4 | 1, 2 => x 1 - x 4 | 1, 3 => x 2 - x 4 | 1, 4 => x 3 - x 4
    | 2, 1 => x 4 - x 3 | 2, 2 => x 0 - x 3 | 2, 3 => x 1 - x 3 | 2, 4 => x 2 - x 3
    | 3, 1 => x 3 - x 2 | 3, 2 => x 4 - x 2 | 3, 3 => x 0 - x 2 | 3, 4 => x 1 - x 2
    | 4, 1 => x 2 - x 1 | 4, 2 => x 3 - x 1 | 4, 3 => x 4 - x 1 | 4, 4 => x 0 - x 1
    | _, _ => 0
  have hm1 : (-1 : Fin 5) = 4 := rfl
  have hm2 : (-2 : Fin 5) = 3 := rfl
  have hm3 : (-3 : Fin 5) = 2 := rfl
  have hm4 : (-4 : Fin 5) = 1 := rfl
  have hQB : Q5 * circ5 x = B5 * Q5 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q5, B5, circ5, Matrix.mul_apply, Fin.sum_univ_five, hm1, hm2, hm3, hm4] <;> ring
  have hBdet : B5.det = sum5 x * M4.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    have hsub : B5.submatrix Fin.succ Fin.succ = M4 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    simp [B5, sum5, hsub]
  have hdet_eq : (circ5 x).det = sum5 x * M4.det := by
    have h1 := congr_arg Matrix.det hQB
    rw [Matrix.det_mul, Matrix.det_mul, hBdet] at h1
    exact mul_left_cancel₀ Q5_det_ne_zero (by linarith)
  have hM4 : 16 * M4.det = circ5Factor x := by
    rw [det_fin_four_explicit]
    exact det_circ5_M4_poly (x 0) (x 1) (x 2) (x 3) (x 4)
  rw [hdet_eq, ← hM4]
  ring

private lemma circ5Factor_nonneg (x : Fin 5 → ℤ) : 0 ≤ circ5Factor x := by
  let c0 := x 0 * x 0 + x 1 * x 2 + x 2 * x 4 + x 3 * x 1 + x 4 * x 3
  let c1 := x 0 * x 3 + x 1 * x 0 + x 2 * x 2 + x 3 * x 4 + x 4 * x 1
  let c2 := x 0 * x 1 + x 1 * x 3 + x 2 * x 0 + x 3 * x 2 + x 4 * x 4
  let c3 := x 0 * x 4 + x 1 * x 1 + x 2 * x 3 + x 3 * x 0 + x 4 * x 2
  let c4 := x 0 * x 2 + x 1 * x 4 + x 2 * x 1 + x 3 * x 3 + x 4 * x 0
  have hid : circ5Factor x =
      4 * ((c0 - c1) ^ 2 + (c0 - c2) ^ 2 + (c0 - c3) ^ 2 + (c0 - c4) ^ 2 +
           (c1 - c2) ^ 2 + (c1 - c3) ^ 2 + (c1 - c4) ^ 2 +
           (c2 - c3) ^ 2 + (c2 - c4) ^ 2 + (c3 - c4) ^ 2) := by
    simp only [circ5Factor, sum5, sq5, q1, q2, c0, c1, c2, c3, c4]
    ring
  rw [hid]
  positivity

private lemma abs_det_circ5 (x : Fin 5 → ℤ) :
    16 * |(circ5 x).det| = |sum5 x| * circ5Factor x := by
  have h1 : |16 * (circ5 x).det| = |sum5 x * circ5Factor x| :=
    congr_arg abs (det_circ5 x)
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 16),
    abs_of_nonneg (circ5Factor_nonneg x)] at h1
  exact h1

private lemma five_sq5_ge (x : Fin 5 → ℤ) : (sum5 x) ^ 2 ≤ 5 * sq5 x := by
  have h : 5 * sq5 x - (sum5 x) ^ 2 =
      (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 0 - x 4) ^ 2 +
      (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 1 - x 4) ^ 2 +
      (x 2 - x 3) ^ 2 + (x 2 - x 4) ^ 2 + (x 3 - x 4) ^ 2 := by
    simp only [sq5, sum5]; ring
  nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 0 - x 3),
    sq_nonneg (x 0 - x 4), sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - x 3),
    sq_nonneg (x 1 - x 4), sq_nonneg (x 2 - x 3), sq_nonneg (x 2 - x 4),
    sq_nonneg (x 3 - x 4)]

/-! ## Section 4: Arithmetic pruning and finite depth-5 canonical pairing check -/

private def target256 : ℤ := 256 * 36860608125

private lemma prune_bound_fin :
    ∀ (k : Fin 14) (m : Fin 83),
      let L5 : ℤ := 2 * k.val + 1
      let S : ℤ := 605 + 2 * m.val
      (L5 ^ 2 ≤ 5 * (770 - S)) →
      (L5 ≠ 9 ∨ (S ≠ 677 ∧ S ≠ 679 ∧ S ≠ 681)) →
      55 * L5 * ((5 * S - 3025) * (5 * (770 - S) - L5 ^ 2)) ^ 2 < target256 := by
  decide

private lemma prune_bound {L5 S : ℤ}
    (hL0 : 0 ≤ L5) (hLodd : L5 % 2 = 1) (hSlo : 605 ≤ S)
    (hD : L5 ^ 2 ≤ 5 * (770 - S)) (hSodd : S % 2 = 1)
    (hne : L5 ≠ 9 ∨ (S ≠ 677 ∧ S ≠ 679 ∧ S ≠ 681)) :
    55 * L5 * ((5 * S - 3025) * (5 * (770 - S) - L5 ^ 2)) ^ 2 < target256 := by
  have hS770 : S ≤ 770 := by nlinarith [sq_nonneg L5]
  have hShi : S ≤ 769 := by omega
  have hLsq : L5 ^ 2 ≤ 825 := by nlinarith
  have hL28 : L5 ≤ 28 := by nlinarith
  have hLhi : L5 ≤ 27 := by omega
  let k : Fin 14 := ⟨((L5 - 1) / 2).toNat, by omega⟩
  let m : Fin 83 := ⟨((S - 605) / 2).toNat, by omega⟩
  have hk : (2 * (k.val : ℤ) + 1) = L5 := by
    simp only [k]; omega
  have hm : (605 + 2 * (m.val : ℤ)) = S := by
    simp only [m]; omega
  have h := prune_bound_fin k m
  dsimp only at h
  rw [hk, hm] at h
  exact h hD hne

/-! ### Depth-5 canonical pairing checker -/

private def pickOne {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (pickOne xs).map fun p => (p.1, x :: p.2)

private def perms4 {α : Type} : List α → List (List α)
  | [a, b, c, d] =>
    [[a,b,c,d], [a,b,d,c], [a,c,b,d], [a,c,d,b], [a,d,b,c], [a,d,c,b],
     [b,a,c,d], [b,a,d,c], [b,c,a,d], [b,c,d,a], [b,d,a,c], [b,d,c,a],
     [c,a,b,d], [c,a,d,b], [c,b,a,d], [c,b,d,a], [c,d,a,b], [c,d,b,a],
     [d,a,b,c], [d,a,c,b], [d,b,a,c], [d,b,c,a], [d,c,a,b], [d,c,b,a]]
  | _ => []

private lemma perm2_cases {α : Type} {u v p q : α} (h : [p, q].Perm [u, v]) :
    (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
  have hp : p ∈ [u, v] := h.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · left
    exact ⟨rfl, (List.cons.inj (List.perm_singleton.mp (List.Perm.cons_inv h))).1⟩
  · right
    have h' : [p, q].Perm [p, u] := h.trans (List.Perm.swap p u [])
    exact ⟨rfl, (List.cons.inj (List.perm_singleton.mp (List.Perm.cons_inv h'))).1⟩

private lemma perm3_cases {α : Type} {u v w p q r : α} (h : [p, q, r].Perm [u, v, w]) :
    [p, q, r] = [u, v, w] ∨ [p, q, r] = [u, w, v] ∨
    [p, q, r] = [v, u, w] ∨ [p, q, r] = [v, w, u] ∨
    [p, q, r] = [w, u, v] ∨ [p, q, r] = [w, v, u] := by
  have hp : p ∈ [u, v, w] := h.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rcases perm2_cases (List.Perm.cons_inv h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · have h' : [p, q, r].Perm [p, u, w] := h.trans (List.Perm.swap p u [w])
    rcases perm2_cases (List.Perm.cons_inv h') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · have h' : [p, q, r].Perm [p, u, v] :=
      h.trans ((List.Perm.swap p v []).cons u |>.trans (List.Perm.swap p u [v]))
    rcases perm2_cases (List.Perm.cons_inv h') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma mem_perms4_of_perm {α : Type} {a b c d : α} {l : List α}
    (h : l.Perm [a, b, c, d]) : l ∈ perms4 [a, b, c, d] := by
  have hlen : l.length = 4 := h.length_eq
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | _⟩⟩⟩⟩ <;> try (simp at hlen)
  have hx : x ∈ [a, b, c, d] := h.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rcases perm3_cases (List.Perm.cons_inv h) with h3 | h3 | h3 | h3 | h3 | h3 <;>
      cases h3 <;> simp [perms4]
  · have h' : [x, y, z, w].Perm [x, a, c, d] := h.trans (List.Perm.swap x a [c, d])
    rcases perm3_cases (List.Perm.cons_inv h') with h3 | h3 | h3 | h3 | h3 | h3 <;>
      cases h3 <;> simp [perms4]
  · have h' : [x, y, z, w].Perm [x, a, b, d] :=
      h.trans (((List.Perm.swap x b [d]).cons a).trans (List.Perm.swap x a [b, d]))
    rcases perm3_cases (List.Perm.cons_inv h') with h3 | h3 | h3 | h3 | h3 | h3 <;>
      cases h3 <;> simp [perms4]
  · have h' : [x, y, z, w].Perm [x, a, b, c] :=
      h.trans ((((List.Perm.swap x c []).cons b).cons a).trans
        (((List.Perm.swap x b [c]).cons a).trans (List.Perm.swap x a [b, c])))
    rcases perm3_cases (List.Perm.cons_inv h') with h3 | h3 | h3 | h3 | h3 | h3 <;>
      cases h3 <;> simp [perms4]

private def allSigns5 : List (List ℤ) :=
  let s : List ℤ := [1, -1]
  s.flatMap fun a => s.flatMap fun b => s.flatMap fun c =>
    s.flatMap fun d => s.map fun e => [a, b, c, d, e]

private lemma mem_allSigns5 {a b c d e : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1) :
    [a, b, c, d, e] ∈ allSigns5 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
  rcases he with rfl | rfl <;> decide

private def checkSigns (fs B : ℤ) (d0 d1 d2 d3 d4 : ℤ) : Bool :=
  allSigns5.all fun sg =>
    match sg with
    | [e0, e1, e2, e3, e4] =>
      let t0 := e0 * d0; let t1 := e1 * d1; let t2 := e2 * d2
      let t3 := e3 * d3; let t4 := e4 * d4
      if t0 + t1 + t2 + t3 + t4 == 9 then
        let q1t := t0 * t1 + t1 * t2 + t2 * t3 + t3 * t4 + t4 * t0
        let q2t := t0 * t2 + t1 * t3 + t2 * t4 + t3 * t0 + t4 * t1
        let dt := q1t - q2t
        let ft := B * B - 20 * dt * dt
        decide (495 * fs * ft < target256)
      else true
    | _ => true

private def checkOrd (S : ℕ) (p0 : ℕ × ℕ) (perm : List (ℕ × ℕ)) : Bool :=
  match perm with
  | [p1, p2, p3, p4] =>
    let s0 : ℤ := Int.ofNat (p0.1 + p0.2)
    let s1 : ℤ := Int.ofNat (p1.1 + p1.2)
    let s2 : ℤ := Int.ofNat (p2.1 + p2.2)
    let s3 : ℤ := Int.ofNat (p3.1 + p3.2)
    let s4 : ℤ := Int.ofNat (p4.1 + p4.2)
    let q1s := s0 * s1 + s1 * s2 + s2 * s3 + s3 * s4 + s4 * s0
    let q2s := s0 * s2 + s1 * s3 + s2 * s4 + s3 * s0 + s4 * s1
    let ds := q1s - q2s
    let A : ℤ := 5 * Int.ofNat S - 3025
    let B : ℤ := 5 * (770 - Int.ofNat S) - 81
    let fs := A * A - 20 * ds * ds
    if 495 * fs * (B * B) < target256 then true
    else checkSigns fs B (Int.ofNat p0.2 - Int.ofNat p0.1) (Int.ofNat p1.2 - Int.ofNat p1.1)
           (Int.ofNat p2.2 - Int.ofNat p2.1) (Int.ofNat p3.2 - Int.ofNat p3.1)
           (Int.ofNat p4.2 - Int.ofNat p4.1)
  | _ => true

private def sumSqPairs (ps : List (ℕ × ℕ)) : ℕ :=
  ps.foldl (fun acc p => acc + (p.1 + p.2) * (p.1 + p.2)) 0

private def checkPairings : ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | 0, [], acc =>
    let S := sumSqPairs acc
    if S == 677 || S == 679 || S == 681 then
      match acc.reverse with
      | p0 :: rest => (perms4 rest).all (checkOrd S p0)
      | [] => true
    else true
  | k + 1, x :: xs, acc =>
    (pickOne xs).all fun p => checkPairings k p.2 ((x, p.1) :: acc)
  | _, _, _ => true

private lemma checkAll_true : checkPairings 5 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [] = true := by
  decide

private lemma sumSqPairs_perm {l₁ l₂ : List (ℕ × ℕ)} (h : l₁.Perm l₂) :
    sumSqPairs l₁ = sumSqPairs l₂ := by
  have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      l.foldl (fun acc p => acc + (p.1 + p.2) * (p.1 + p.2)) init =
        init + (l.map fun p => (p.1 + p.2) * (p.1 + p.2)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  simp only [sumSqPairs, hfold, zero_add]
  exact (h.map _).sum_eq

private lemma pickOne_spec {xs : List ℕ} {y : ℕ} (hy : y ∈ xs) :
    ∃ rest, (y, rest) ∈ pickOne xs ∧ xs.Perm (y :: rest) ∧
      (xs.Pairwise (· < ·) → rest.Pairwise (· < ·)) := by
  induction xs with
  | nil => simp at hy
  | cons a tl ih =>
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨tl, List.mem_cons_self .., List.Perm.refl _, fun h => (List.pairwise_cons.mp h).2⟩
    · obtain ⟨rest, hpick, hperm, hpw⟩ := ih hmem
      refine ⟨a :: rest, ?_, ?_, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(y, rest), hpick, rfl⟩)
      · exact (hperm.cons a).trans (List.Perm.swap y a rest)
      · intro h
        obtain ⟨hlt, htl⟩ := List.pairwise_cons.mp h
        refine List.pairwise_cons.mpr ⟨?_, hpw htl⟩
        intro z hz
        exact hlt z (hperm.symm.subset (List.mem_cons_of_mem y hz))

private lemma checkPairings_complete :
    ∀ (ps : List (ℕ × ℕ)) (xs : List ℕ) (acc : List (ℕ × ℕ)),
      checkPairings ps.length xs acc = true →
      xs.Pairwise (· < ·) →
      (∀ p ∈ ps, p.1 < p.2) →
      (ps.map Prod.fst).Pairwise (· < ·) →
      (ps.flatMap fun p => [p.1, p.2]).Perm xs →
      let full := acc.reverse ++ ps
      let S := sumSqPairs full
      (S = 677 ∨ S = 679 ∨ S = 681) →
      match full with
      | p0 :: rest => ∀ perm ∈ perms4 rest, checkOrd S p0 perm = true
      | [] => True := by
  intro ps
  induction ps with
  | nil =>
    intro xs acc hchk _ _ _ hperm
    have hnil : xs = [] := hperm.nil_eq.symm
    subst hnil
    dsimp only
    intro hS
    simp only [List.length_nil, checkPairings] at hchk
    have hrev_S : sumSqPairs acc = sumSqPairs (acc.reverse ++ []) := by
      rw [List.append_nil]
      exact sumSqPairs_perm (List.reverse_perm acc).symm
    rw [hrev_S] at hchk
    have hcond : (sumSqPairs (acc.reverse ++ []) == 677 ||
                  sumSqPairs (acc.reverse ++ []) == 679 ||
                  sumSqPairs (acc.reverse ++ []) == 681) = true := by
      rw [List.append_nil] at hS ⊢
      rcases hS with h | h | h <;> simp [h]
    rw [if_pos hcond] at hchk
    rw [List.append_nil] at hchk ⊢
    cases hrev : acc.reverse with
    | nil => trivial
    | cons p0 rest =>
      rw [hrev] at hchk
      exact List.all_eq_true.mp hchk
  | cons ab rest_ps ih =>
    rcases ab with ⟨a, b⟩
    intro xs acc hchk hxs hlt hfst hperm
    cases xs with
    | nil =>
      have := hperm.length_eq
      simp at this
    | cons x xt =>
      have ha_lt_b : a < b := hlt (a, b) (List.mem_cons_self ..)
      have ha_lt_rest : ∀ p ∈ rest_ps, a < p.1 := by
        have h1 := (List.pairwise_cons.mp hfst).1
        intro p hp
        exact h1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have ha_le_x : a ≤ x := by
        have hx_in : x ∈ ((a, b) :: rest_ps).flatMap (fun p => [p.1, p.2]) :=
          hperm.symm.subset (List.mem_cons_self ..)
        simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_flatMap] at hx_in
        rcases hx_in with (rfl | rfl) | ⟨p, hp, rfl | rfl⟩
        · exact le_rfl
        · exact le_of_lt ha_lt_b
        · exact le_of_lt (ha_lt_rest p hp)
        · exact le_of_lt (lt_trans (ha_lt_rest p hp) (hlt p (List.mem_cons_of_mem _ hp)))
      have hx_le_a : x ≤ a := by
        have ha_in : a ∈ x :: xt := hperm.subset (by simp)
        rcases List.mem_cons.mp ha_in with rfl | hmem
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hxs).1 a hmem)
      have hax : a = x := le_antisymm ha_le_x hx_le_a
      subst hax
      have hb_in_xt : b ∈ xt := by
        have hb_in : b ∈ a :: xt := hperm.subset (by simp)
        rcases List.mem_cons.mp hb_in with hba | hmem
        · omega
        · exact hmem
      obtain ⟨rest, hpick, hperm_xt, hpw_rest⟩ := pickOne_spec hb_in_xt
      have hperm_flat : (rest_ps.flatMap fun p => [p.1, p.2]).Perm rest := by
        have h1 : (a :: b :: rest_ps.flatMap fun p => [p.1, p.2]).Perm (a :: b :: rest) := by
          simpa [List.flatMap_cons] using hperm.trans (hperm_xt.cons a)
        exact List.Perm.cons_inv (List.Perm.cons_inv h1)
      simp only [List.length_cons, checkPairings] at hchk
      have hchk_next : checkPairings rest_ps.length rest ((a, b) :: acc) = true :=
        List.all_eq_true.mp hchk (b, rest) hpick
      have hih := ih rest ((a, b) :: acc) hchk_next
        (hpw_rest (List.pairwise_cons.mp hxs).2)
        (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
        (List.pairwise_cons.mp hfst).2
        hperm_flat
      have hfull : ((a, b) :: acc).reverse ++ rest_ps = acc.reverse ++ (a, b) :: rest_ps := by
        simp [List.reverse_cons, List.append_assoc]
      simpa only [hfull] using hih

/-! ### Connecting any `p : Equiv.Perm (Fin 10)` with `p 0 = 0` to `checkAll_true` -/

private lemma sum_univ_fin10 (f : Fin 10 → ℤ) :
    ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc]
  ring

private lemma circ10_det_abs_lt_of_zero (p : Equiv.Perm (Fin 10)) (hp0 : p 0 = 0) :
    |(circ 10 p).det| < 36860608125 := by
  let c : Fin 10 → ℤ := fun k => ((p k).val : ℤ) + 1
  have hcirc : circ 10 p = circ10 c := by
    ext i j; rfl
  rw [hcirc]
  let s := sVec c
  let t := tVec c
  have hdet : (circ10 c).det = (circ5 s).det * (circ5 t).det := det_circ10 c
  have hsum_c : ∑ k : Fin 10, c k = 55 := by
    have hcomp : ∑ k : Fin 10, (((p k).val : ℤ) + 1) = ∑ k : Fin 10, ((k.val : ℤ) + 1) :=
      Equiv.sum_comp p (fun k : Fin 10 => ((k.val : ℤ) + 1))
    rw [hcomp]; decide
  have hsq_c : ∑ k : Fin 10, (c k) ^ 2 = 385 := by
    have hcomp : ∑ k : Fin 10, (((p k).val : ℤ) + 1) ^ 2 = ∑ k : Fin 10, ((k.val : ℤ) + 1) ^ 2 :=
      Equiv.sum_comp p (fun k : Fin 10 => ((k.val : ℤ) + 1) ^ 2)
    rw [hcomp]; decide
  have hc0 : Fin.castAdd 5 (0 : Fin 5) = (0 : Fin 10) := rfl
  have hc1 : Fin.castAdd 5 (1 : Fin 5) = (1 : Fin 10) := rfl
  have hc2 : Fin.castAdd 5 (2 : Fin 5) = (2 : Fin 10) := rfl
  have hc3 : Fin.castAdd 5 (3 : Fin 5) = (3 : Fin 10) := rfl
  have hc4 : Fin.castAdd 5 (4 : Fin 5) = (4 : Fin 10) := rfl
  have hn0 : Fin.natAdd 5 (0 : Fin 5) = (5 : Fin 10) := rfl
  have hn1 : Fin.natAdd 5 (1 : Fin 5) = (6 : Fin 10) := rfl
  have hn2 : Fin.natAdd 5 (2 : Fin 5) = (7 : Fin 10) := rfl
  have hn3 : Fin.natAdd 5 (3 : Fin 5) = (8 : Fin 10) := rfl
  have hn4 : Fin.natAdd 5 (4 : Fin 5) = (9 : Fin 10) := rfl
  have hsum_s : sum5 s = 55 := by
    have h1 : sum5 s = ∑ k : Fin 10, c k := by
      rw [sum_univ_fin10]
      simp only [sum5, s, sVec, hc0, hc1, hc2, hc3, hc4, hn0, hn1, hn2, hn3, hn4]
      ring
    rw [h1, hsum_c]
  have hsq_st : sq5 s + sq5 t = 770 := by
    have h1 : sq5 s + sq5 t = 2 * ∑ k : Fin 10, (c k) ^ 2 := by
      rw [sum_univ_fin10]
      simp only [sq5, s, t, sVec, tVec, sgn5, hc0, hc1, hc2, hc3, hc4, hn0, hn1, hn2, hn3, hn4]
      norm_num
      ring
    rw [h1, hsq_c]; norm_num
  have hS_odd : sq5 s % 2 = 1 := by
    have h1 : ∀ a : ℤ, (a ^ 2 - a) % 2 = 0 := by
      intro a
      set q := a / 2
      rcases Int.emod_two_eq_zero_or_one a with h | h
      · have hq : a = 2 * q := by omega
        have : a ^ 2 - a = 2 * (2 * q ^ 2 - q) := by rw [hq]; ring
        omega
      · have hq : a = 2 * q + 1 := by omega
        have : a ^ 2 - a = 2 * (2 * q ^ 2 + q) := by rw [hq]; ring
        omega
    have hmod : (sq5 s - sum5 s) % 2 = 0 := by
      have : sq5 s - sum5 s =
          ((s 0) ^ 2 - s 0) + ((s 1) ^ 2 - s 1) + ((s 2) ^ 2 - s 2) +
          ((s 3) ^ 2 - s 3) + ((s 4) ^ 2 - s 4) := by
        simp only [sq5, sum5]; ring
      rw [this]
      have h0 := h1 (s 0); have h1' := h1 (s 1); have h2 := h1 (s 2)
      have h3 := h1 (s 3); have h4 := h1 (s 4)
      omega
    rw [hsum_s] at hmod
    omega
  have hL_odd : |sum5 t| % 2 = 1 := by
    have hdiff : (sum5 s - sum5 t) % 2 = 0 := by
      have : sum5 s - sum5 t =
          2 * (c 5 + c 1 + c 7 + c 3 + c 9) := by
        simp only [sum5, s, t, sVec, tVec, sgn5, hc0, hc1, hc2, hc3, hc4, hn0, hn1, hn2, hn3, hn4]
        norm_num
        ring
      omega
    rw [hsum_s] at hdiff
    rcases le_or_gt 0 (sum5 t) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  have hS_ge : 605 ≤ sq5 s := by
    have h0 : (3025 : ℤ) ≤ 5 * sq5 s := by
      have h := five_sq5_ge s
      rw [hsum_s] at h
      norm_num at h
      exact h
    linarith
  have hD_ge : |sum5 t| ^ 2 ≤ 5 * (770 - sq5 s) := by
    have h := five_sq5_ge t
    rw [sq_abs]
    have ht : sq5 t = 770 - sq5 s := eq_sub_of_add_eq' hsq_st
    rw [ht] at h
    exact h
  suffices h256 : 256 * |(circ10 c).det| < target256 by
    unfold target256 at h256
    linarith
  have h256_eq : 256 * |(circ10 c).det| =
      55 * |sum5 t| * circ5Factor s * circ5Factor t := by
    have hs16 := abs_det_circ5 s
    have ht16 := abs_det_circ5 t
    rw [hsum_s, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 55)] at hs16
    calc
      256 * |(circ10 c).det| = (16 * |(circ5 s).det|) * (16 * |(circ5 t).det|) := by
        rw [hdet, abs_mul]; ring
      _ = (55 * circ5Factor s) * (|sum5 t| * circ5Factor t) := by rw [hs16, ht16]
      _ = 55 * |sum5 t| * circ5Factor s * circ5Factor t := by ring
  by_cases hcase : |sum5 t| = 9 ∧ (sq5 s = 677 ∨ sq5 s = 679 ∨ sq5 s = 681)
  · rcases hcase with ⟨hL9, hS_val⟩
    let t' : Fin 5 → ℤ := if sum5 t = 9 then t else fun r => -t r
    have hsum_t' : sum5 t' = 9 := by
      dsimp only [t']
      split_ifs with h
      · exact h
      · have hneg : sum5 t = -9 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 9) |>.mp hL9 with h1 | h2
          · exact absurd h1 h
          · exact h2
        simp only [sum5] at hneg ⊢
        omega
    have hfac_t' : circ5Factor t' = circ5Factor t := by
      dsimp only [t']
      split_ifs
      · rfl
      · simp only [circ5Factor, sum5, sq5, q1, q2]; ring
    let cNat : Fin 10 → ℕ := fun k => (p k).val + 1
    let pairOf (r : Fin 5) : ℕ × ℕ :=
      let a := cNat (Fin.castAdd 5 r)
      let b := cNat (Fin.natAdd 5 r)
      if a < b then (a, b) else (b, a)
    have hc_eq : ∀ k : Fin 10, c k = Int.ofNat (cNat k) := fun k => by
      simp [c, cNat]
    have hcNat_inj : Function.Injective cNat := by
      intro i j h
      apply p.injective
      exact Fin.ext (by simp only [cNat] at h; omega)
    have hpair_lt : ∀ r : Fin 5, (pairOf r).1 < (pairOf r).2 := by
      intro r
      simp only [pairOf]
      split_ifs with h
      · exact h
      · have hne : cNat (Fin.castAdd 5 r) ≠ cNat (Fin.natAdd 5 r) := by
          intro heq
          have := congr_arg Fin.val (hcNat_inj heq)
          simp [Fin.castAdd, Fin.natAdd] at this
        omega
    have hpair_sum : ∀ r : Fin 5, Int.ofNat ((pairOf r).1 + (pairOf r).2) = s r := by
      intro r
      simp only [pairOf, s, sVec, hc_eq, Int.ofNat_eq_natCast, Nat.cast_add]
      split_ifs <;> ring
    have hpair_diff : ∀ r : Fin 5,
        ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
          t' r = e * (Int.ofNat (pairOf r).2 - Int.ofNat (pairOf r).1) := by
      intro r
      have ht_raw : t r = sgn5 r * (Int.ofNat (cNat (Fin.castAdd 5 r)) -
          Int.ofNat (cNat (Fin.natAdd 5 r))) := by
        simp [t, tVec, hc_eq]
      have hsgn_pm : sgn5 r = 1 ∨ sgn5 r = -1 := by
        unfold sgn5; split_ifs <;> simp
      have hpm : t' r = t r ∨ t' r = -t r := by
        dsimp only [t']; split_ifs <;> simp
      simp only [pairOf]
      split_ifs with hlt
      · rcases hpm with ht' | ht' <;> rcases hsgn_pm with hs | hs
        · exact ⟨-1, Or.inr rfl, by rw [ht', ht_raw, hs]; ring⟩
        · exact ⟨1, Or.inl rfl, by rw [ht', ht_raw, hs]; ring⟩
        · exact ⟨1, Or.inl rfl, by rw [ht', ht_raw, hs]; ring⟩
        · exact ⟨-1, Or.inr rfl, by rw [ht', ht_raw, hs]; ring⟩
      · rcases hpm with ht' | ht' <;> rcases hsgn_pm with hs | hs
        · exact ⟨1, Or.inl rfl, by rw [ht', ht_raw, hs]⟩
        · exact ⟨-1, Or.inr rfl, by rw [ht', ht_raw, hs]⟩
        · exact ⟨-1, Or.inr rfl, by rw [ht', ht_raw, hs]; ring⟩
        · exact ⟨1, Or.inl rfl, by rw [ht', ht_raw, hs]; ring⟩
    have hpair0_fst : (pairOf 0).1 = 1 := by
      have h0 : cNat (Fin.castAdd 5 (0 : Fin 5)) = 1 := by
        simp [cNat, hc0, hp0]
      have hne : cNat (Fin.castAdd 5 (0 : Fin 5)) ≠ cNat (Fin.natAdd 5 (0 : Fin 5)) := by
        intro heq
        have := congr_arg Fin.val (hcNat_inj heq)
        simp [hc0] at this
      have hge : 1 ≤ cNat (Fin.natAdd 5 (0 : Fin 5)) := by simp [cNat]
      simp only [pairOf, h0]
      rw [if_pos (by omega)]
    let rawPairs : List (ℕ × ℕ) := [pairOf 0, pairOf 1, pairOf 2, pairOf 3, pairOf 4]
    have hflat_perm : (rawPairs.flatMap fun x => [x.1, x.2]).Perm [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by
      have hpair_perm : ∀ r : Fin 5,
          [(pairOf r).1, (pairOf r).2].Perm [cNat (Fin.castAdd 5 r), cNat (Fin.natAdd 5 r)] := by
        intro r
        simp only [pairOf]
        split_ifs
        · exact List.Perm.refl _
        · exact List.Perm.swap _ _ []
      have h1 : (rawPairs.flatMap fun x => [x.1, x.2]).Perm
          [cNat 0, cNat 5, cNat 1, cNat 6, cNat 2, cNat 7, cNat 3, cNat 8, cNat 4, cNat 9] := by
        simp only [rawPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact (hpair_perm 0).append ((hpair_perm 1).append
          ((hpair_perm 2).append ((hpair_perm 3).append (hpair_perm 4))))
      have h2 : [cNat 0, cNat 5, cNat 1, cNat 6, cNat 2, cNat 7, cNat 3, cNat 8, cNat 4, cNat 9].Perm
          ((List.finRange 10).map cNat) := by
        have hidx : ([0, 5, 1, 6, 2, 7, 3, 8, 4, 9] : List (Fin 10)).Perm (List.finRange 10) := by
          decide
        simpa using hidx.map cNat
      have h3 : ((List.finRange 10).map cNat).Perm [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by
        have hmap_p : ((List.finRange 10).map p).Perm (List.finRange 10) := by
          refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange 10)).mpr ?_
          · exact (List.nodup_finRange 10).map p.injective
          · intro x
            simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
            exact ⟨p.symm x, by simp⟩
        have h4 : ((List.finRange 10).map cNat) =
            ((List.finRange 10).map p).map (fun x : Fin 10 => x.val + 1) := by
          simp [List.map_map, cNat, Function.comp_def]
        rw [h4]
        have h5 : ((List.finRange 10).map (fun x : Fin 10 => x.val + 1)) =
            [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
        rw [← h5]
        exact hmap_p.map _
      exact h1.trans (h2.trans h3)
    let tailRaw : List (ℕ × ℕ) := [pairOf 1, pairOf 2, pairOf 3, pairOf 4]
    let tailSorted : List (ℕ × ℕ) := tailRaw.insertionSort (fun x y => decide (x.1 ≤ y.1))
    let ps : List (ℕ × ℕ) := pairOf 0 :: tailSorted
    have htail_perm : tailSorted.Perm tailRaw :=
      List.perm_insertionSort (fun x y => decide (x.1 ≤ y.1)) tailRaw
    have hps_perm : ps.Perm rawPairs := htail_perm.cons (pairOf 0)
    have hps_flat_perm : (ps.flatMap fun x => [x.1, x.2]).Perm [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] :=
      (hps_perm.flatMap (fun _ _ => List.Perm.refl _)).trans hflat_perm
    have hps_nodup_flat : (ps.flatMap fun x => [x.1, x.2]).Nodup := by
      have h10 : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).Nodup := by decide
      exact hps_flat_perm.nodup_iff.mpr h10
    have hps_fst_nodup : (ps.map Prod.fst).Nodup := by
      have hsub : (ps.map Prod.fst).Sublist (ps.flatMap fun x => [x.1, x.2]) := by
        clear hps_nodup_flat hps_flat_perm hps_perm
        induction ps with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
          exact List.Sublist.cons_cons a.1 (List.Sublist.cons a.2 ih)
      exact hps_nodup_flat.sublist hsub
    have htail_sorted_le : tailSorted.Pairwise (fun x y => x.1 ≤ y.1) := by
      have hpw := List.pairwise_insertionSort (fun x y : ℕ × ℕ => decide (x.1 ≤ y.1)) tailRaw
      refine hpw.imp ?_
      intro a b hab
      exact of_decide_eq_true hab
    have hps_le : ps.Pairwise (fun x y => x.1 ≤ y.1) := by
      refine List.pairwise_cons.mpr ⟨?_, htail_sorted_le⟩
      intro y hy
      rw [hpair0_fst]
      have hy_in : y.1 ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] :=
        hps_flat_perm.subset (List.mem_flatMap.mpr ⟨y, List.mem_cons_of_mem _ hy, by simp⟩)
      have hge1 : ∀ z ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ), 1 ≤ z := by decide
      exact hge1 y.1 hy_in
    have hps_fst_lt : (ps.map Prod.fst).Pairwise (· < ·) := by
      have haux : ∀ L : List ℕ, L.Pairwise (· ≤ ·) → L.Nodup → L.Pairwise (· < ·) := by
        intro L hle hnd
        induction L with
        | nil => exact List.Pairwise.nil
        | cons a l ih =>
          rw [List.pairwise_cons] at hle ⊢
          rw [List.nodup_cons] at hnd
          exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun heq => hnd.1 (heq ▸ hb)), ih hle.2 hnd.2⟩
      exact haux _ (List.pairwise_map.mpr hps_le) hps_fst_nodup
    have hps_lt : ∀ x ∈ ps, x.1 < x.2 := by
      intro x hx
      have hx_raw : x ∈ rawPairs := hps_perm.subset hx
      simp only [rawPairs, List.mem_cons, List.not_mem_nil, or_false] at hx_raw
      rcases hx_raw with rfl | rfl | rfl | rfl | rfl <;> exact hpair_lt _
    have hps_len : ps.length = 5 := by
      have := hps_perm.length_eq
      simpa [rawPairs] using this
    have h10_pw : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).Pairwise (· < ·) := by decide
    have hS_nat : Int.ofNat (sumSqPairs ps) = sq5 s := by
      rw [sumSqPairs_perm hps_perm]
      simp only [sumSqPairs, rawPairs, List.foldl_cons, List.foldl_nil, zero_add,
        Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, sq5]
      have h0 := hpair_sum 0; have h1 := hpair_sum 1; have h2 := hpair_sum 2
      have h3 := hpair_sum 3; have h4 := hpair_sum 4
      simp only [Int.ofNat_eq_natCast, Nat.cast_add] at h0 h1 h2 h3 h4
      rw [h0, h1, h2, h3, h4]
      ring
    have hS_nat_cases : sumSqPairs ps = 677 ∨ sumSqPairs ps = 679 ∨ sumSqPairs ps = 681 := by
      rw [← hS_nat] at hS_val
      rcases hS_val with h | h | h
      · exact Or.inl (Int.ofNat.inj h)
      · exact Or.inr (Or.inl (Int.ofNat.inj h))
      · exact Or.inr (Or.inr (Int.ofNat.inj h))
    have hchk_all := checkPairings_complete ps [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] []
      (by rw [hps_len]; exact checkAll_true) h10_pw hps_lt hps_fst_lt hps_flat_perm
    simp only [List.reverse_nil, List.nil_append] at hchk_all
    have hchk_ps := hchk_all hS_nat_cases
    have htail_len : tailSorted.length = 4 := by
      have := htail_perm.length_eq
      simpa [tailRaw] using this
    rcases hts : tailSorted with _ | ⟨q1p, _ | ⟨q2p, _ | ⟨q3p, _ | ⟨q4p, _ | _⟩⟩⟩⟩ <;>
      try (rw [hts] at htail_len; simp at htail_len)
    have htail_mem : tailRaw ∈ perms4 tailSorted := by
      rw [hts]
      exact mem_perms4_of_perm (hts ▸ htail_perm.symm)
    have hcheck_ord : checkOrd (sumSqPairs ps) (pairOf 0) tailRaw = true :=
      hchk_ps tailRaw htail_mem
    dsimp only [checkOrd, tailRaw] at hcheck_ord
    have hs0 := hpair_sum 0; have hs1 := hpair_sum 1; have hs2 := hpair_sum 2
    have hs3 := hpair_sum 3; have hs4 := hpair_sum 4
    have hfs_eq :
        (5 * Int.ofNat (sumSqPairs ps) - 3025) * (5 * Int.ofNat (sumSqPairs ps) - 3025) -
          20 *
            (Int.ofNat ((pairOf 0).1 + (pairOf 0).2) * Int.ofNat ((pairOf 1).1 + (pairOf 1).2) +
              Int.ofNat ((pairOf 1).1 + (pairOf 1).2) * Int.ofNat ((pairOf 2).1 + (pairOf 2).2) +
              Int.ofNat ((pairOf 2).1 + (pairOf 2).2) * Int.ofNat ((pairOf 3).1 + (pairOf 3).2) +
              Int.ofNat ((pairOf 3).1 + (pairOf 3).2) * Int.ofNat ((pairOf 4).1 + (pairOf 4).2) +
              Int.ofNat ((pairOf 4).1 + (pairOf 4).2) * Int.ofNat ((pairOf 0).1 + (pairOf 0).2) -
             (Int.ofNat ((pairOf 0).1 + (pairOf 0).2) * Int.ofNat ((pairOf 2).1 + (pairOf 2).2) +
              Int.ofNat ((pairOf 1).1 + (pairOf 1).2) * Int.ofNat ((pairOf 3).1 + (pairOf 3).2) +
              Int.ofNat ((pairOf 2).1 + (pairOf 2).2) * Int.ofNat ((pairOf 4).1 + (pairOf 4).2) +
              Int.ofNat ((pairOf 3).1 + (pairOf 3).2) * Int.ofNat ((pairOf 0).1 + (pairOf 0).2) +
              Int.ofNat ((pairOf 4).1 + (pairOf 4).2) * Int.ofNat ((pairOf 1).1 + (pairOf 1).2))) *
            (Int.ofNat ((pairOf 0).1 + (pairOf 0).2) * Int.ofNat ((pairOf 1).1 + (pairOf 1).2) +
              Int.ofNat ((pairOf 1).1 + (pairOf 1).2) * Int.ofNat ((pairOf 2).1 + (pairOf 2).2) +
              Int.ofNat ((pairOf 2).1 + (pairOf 2).2) * Int.ofNat ((pairOf 3).1 + (pairOf 3).2) +
              Int.ofNat ((pairOf 3).1 + (pairOf 3).2) * Int.ofNat ((pairOf 4).1 + (pairOf 4).2) +
              Int.ofNat ((pairOf 4).1 + (pairOf 4).2) * Int.ofNat ((pairOf 0).1 + (pairOf 0).2) -
             (Int.ofNat ((pairOf 0).1 + (pairOf 0).2) * Int.ofNat ((pairOf 2).1 + (pairOf 2).2) +
              Int.ofNat ((pairOf 1).1 + (pairOf 1).2) * Int.ofNat ((pairOf 3).1 + (pairOf 3).2) +
              Int.ofNat ((pairOf 2).1 + (pairOf 2).2) * Int.ofNat ((pairOf 4).1 + (pairOf 4).2) +
              Int.ofNat ((pairOf 3).1 + (pairOf 3).2) * Int.ofNat ((pairOf 0).1 + (pairOf 0).2) +
              Int.ofNat ((pairOf 4).1 + (pairOf 4).2) * Int.ofNat ((pairOf 1).1 + (pairOf 1).2))) =
        circ5Factor s := by
      rw [hS_nat, hs0, hs1, hs2, hs3, hs4]
      simp only [circ5Factor, hsum_s, q1, q2]
      ring
    have hB_eq : (5 * (770 - Int.ofNat (sumSqPairs ps)) - 81) = 5 * sq5 t' - (sum5 t') ^ 2 := by
      have hsq_t' : sq5 t' = sq5 t := by
        dsimp only [t']; split_ifs
        · rfl
        · simp only [sq5]; ring
      rw [hS_nat, hsq_t', hsum_t']
      have ht : sq5 t = 770 - sq5 s := eq_sub_of_add_eq' hsq_st
      rw [ht]; ring
    rw [h256_eq, hL9, ← hfac_t']
    split_ifs at hcheck_ord with hquick
    · have hfs0 : 0 ≤ circ5Factor s := circ5Factor_nonneg s
      have hft_le : circ5Factor t' ≤ (5 * sq5 t' - (sum5 t') ^ 2) ^ 2 := by
        unfold circ5Factor; exact sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))
      rw [hfs_eq, hB_eq] at hquick
      have hmul : 495 * circ5Factor s * circ5Factor t' ≤
          495 * circ5Factor s * ((5 * sq5 t' - (sum5 t') ^ 2) * (5 * sq5 t' - (sum5 t') ^ 2)) := by
        have hsq : (5 * sq5 t' - (sum5 t') ^ 2) ^ 2 =
            (5 * sq5 t' - (sum5 t') ^ 2) * (5 * sq5 t' - (sum5 t') ^ 2) := by ring
        rw [← hsq]
        exact mul_le_mul_of_nonneg_left hft_le (mul_nonneg (by norm_num) hfs0)
      have hgoal_eq : 55 * 9 * circ5Factor s * circ5Factor t' = 495 * circ5Factor s * circ5Factor t' := by ring
      rw [hgoal_eq]
      exact lt_of_le_of_lt hmul hquick
    · obtain ⟨e0, he0, ht0⟩ := hpair_diff 0
      obtain ⟨e1, he1, ht1⟩ := hpair_diff 1
      obtain ⟨e2, he2, ht2⟩ := hpair_diff 2
      obtain ⟨e3, he3, ht3⟩ := hpair_diff 3
      obtain ⟨e4, he4, ht4⟩ := hpair_diff 4
      have hsg_mem : [e0, e1, e2, e3, e4] ∈ allSigns5 :=
        mem_allSigns5 he0 he1 he2 he3 he4
      have hcheck_sg := List.all_eq_true.mp hcheck_ord [e0, e1, e2, e3, e4] hsg_mem
      dsimp only [checkSigns] at hcheck_sg
      rw [← ht0, ← ht1, ← ht2, ← ht3, ← ht4] at hcheck_sg
      have hsum9 : (t' 0 + t' 1 + t' 2 + t' 3 + t' 4 == 9) = true := by
        simpa [sum5] using hsum_t'
      rw [if_pos hsum9] at hcheck_sg
      have hlt_final := of_decide_eq_true hcheck_sg
      rw [hfs_eq, hB_eq] at hlt_final
      have hft_eq :
          (5 * sq5 t' - (sum5 t') ^ 2) * (5 * sq5 t' - (sum5 t') ^ 2) -
            20 *
              (t' 0 * t' 1 + t' 1 * t' 2 + t' 2 * t' 3 + t' 3 * t' 4 + t' 4 * t' 0 -
               (t' 0 * t' 2 + t' 1 * t' 3 + t' 2 * t' 4 + t' 3 * t' 0 + t' 4 * t' 1)) *
              (t' 0 * t' 1 + t' 1 * t' 2 + t' 2 * t' 3 + t' 3 * t' 4 + t' 4 * t' 0 -
               (t' 0 * t' 2 + t' 1 * t' 3 + t' 2 * t' 4 + t' 3 * t' 0 + t' 4 * t' 1)) =
          circ5Factor t' := by
        simp only [circ5Factor, q1, q2]; ring
      rw [hft_eq] at hlt_final
      have hgoal_eq : 55 * 9 * circ5Factor s * circ5Factor t' = 495 * circ5Factor s * circ5Factor t' := by ring
      rw [hgoal_eq]
      exact hlt_final
  · have hne : |sum5 t| ≠ 9 ∨ (sq5 s ≠ 677 ∧ sq5 s ≠ 679 ∧ sq5 s ≠ 681) := by
      by_cases hL9 : |sum5 t| = 9
      · right
        refine ⟨?_, ?_, ?_⟩
        · intro h; exact hcase ⟨hL9, Or.inl h⟩
        · intro h; exact hcase ⟨hL9, Or.inr (Or.inl h)⟩
        · intro h; exact hcase ⟨hL9, Or.inr (Or.inr h)⟩
      · exact Or.inl hL9
    have hpr := prune_bound (abs_nonneg _) hL_odd hS_ge hD_ge hS_odd hne
    have hfs_le : circ5Factor s ≤ (5 * sq5 s - 3025) ^ 2 := by
      unfold circ5Factor; rw [hsum_s]
      exact sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))
    have hft_le : circ5Factor t ≤ (5 * (770 - sq5 s) - |sum5 t| ^ 2) ^ 2 := by
      unfold circ5Factor; rw [sq_abs]
      have hD : sq5 t = 770 - sq5 s := eq_sub_of_add_eq' hsq_st
      rw [hD]
      exact sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))
    have hfs0 : 0 ≤ circ5Factor s := circ5Factor_nonneg s
    have hft0 : 0 ≤ circ5Factor t := circ5Factor_nonneg t
    have hmul_le : circ5Factor s * circ5Factor t ≤
        ((5 * sq5 s - 3025) * (5 * (770 - sq5 s) - |sum5 t| ^ 2)) ^ 2 := by
      have h1 : circ5Factor s * circ5Factor t ≤
          (5 * sq5 s - 3025) ^ 2 * (5 * (770 - sq5 s) - |sum5 t| ^ 2) ^ 2 :=
        mul_le_mul hfs_le hft_le hft0 (sq_nonneg _)
      simpa [mul_pow] using h1
    have hcoef : 0 ≤ 55 * |sum5 t| := mul_nonneg (by norm_num) (abs_nonneg _)
    have hle : 256 * |(circ10 c).det| ≤
        55 * |sum5 t| * ((5 * sq5 s - 3025) * (5 * (770 - sq5 s) - |sum5 t| ^ 2)) ^ 2 := by
      rw [h256_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul_le hcoef
    exact lt_of_le_of_lt hle hpr

theorem circ10_det_lt (p : Equiv.Perm (Fin 10)) :
    (circ 10 p).det < 36860608125 := by
  let k : Fin 10 := p.symm 0
  let σ : Equiv.Perm (Fin 10) := Equiv.addRight k
  let p' : Equiv.Perm (Fin 10) := σ.trans p
  have hp'0 : p' 0 = 0 := by
    simp [p', σ, k]
  have hsub : circ 10 p' = (circ 10 p).submatrix id σ := by
    ext i j
    simp [circ, p', σ, sub_add_eq_add_sub, add_sub_assoc]
  have hdet_abs : |(circ 10 p').det| = |(circ 10 p).det| := by
    rw [hsub, Matrix.det_permute' σ (circ 10 p), abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hlt := circ10_det_abs_lt_of_zero p' hp'0
  rw [hdet_abs] at hlt
  exact lt_of_le_of_lt (le_abs_self _) hlt

end OMA.A328029Disproof

open OMA.A328029Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328029.main) := by
  intro h
  obtain ⟨p, -, hmax⟩ := h 10 (by omega)
  have hle : (36860608125 : ℤ) ≤ (OMA.S_oeis_a328029.circ 10 p).det :=
    hmax target_mem_latinDets
  have hlt : (OMA.S_oeis_a328029.circ 10 p).det < 36860608125 :=
    circ10_det_lt p
  omega
