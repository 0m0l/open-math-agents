import OMAStatements.S_mo_224121

/-!
# A four-dimensional counterexample to the second inequality

Source: https://mathoverflow.net/questions/224121
Credit: @damred

Take k = 1 and the positive definite integer matrices A and
B = I + FᵀF specified below. All determinant arithmetic is checked over
the integers, using a four-term dot product and expansion along row zero.
The final step transports this strict inequality to complex matrices.

Discovery: after dividing both matrices by 10^18, the first three
coordinates of A are large and the last equals one. The product AB
after scaling is nearly upper triangular and highly nonnormal. Writing
C = (AB)(AB)ᵀ and D = (AB)ᵀ(AB), the search tuned the last column so
that the sum of squared lengths of CD and DC on the last basis vector
drops below two. This guided the search only; the proof checks the
full determinants directly. No assertion about the first inequality is
needed to refute the conjunction.
-/

open Matrix
open scoped ComplexOrder

namespace DetExample

private abbrev M := Matrix (Fin 4) (Fin 4) ℤ
private abbrev N := Matrix (Fin 4) (Fin 4) ℂ

private def A : M :=
  diagonal ![10^34, 10^28, 10^22, 10^18]

private def F : M :=
  !![1, 110, 200, -1;
     0, 1000, 400000, 19000;
     0, 0, 1000000, -6000000;
     0, 0, 0, 1000000000]

private def mx (P Q : M) : M := Matrix.of fun i j =>
    P i 0 * Q 0 j + P i 1 * Q 1 j + P i 2 * Q 2 j + P i 3 * Q 3 j

private theorem mx_eq (P Q : M) : mx P Q = P * Q := by
  ext i j
  simp [mx, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]

private def B : M := 1 + mx Fᵀ F

private def d3 (P : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  P 0 0 * P 1 1 * P 2 2 - P 0 0 * P 1 2 * P 2 1
  - P 0 1 * P 1 0 * P 2 2 + P 0 1 * P 1 2 * P 2 0
  + P 0 2 * P 1 0 * P 2 1 - P 0 2 * P 1 1 * P 2 0

private def dd (P : M) : ℤ :=
  let co := fun j : Fin 4 => (-1 : ℤ) ^ j.val * P 0 j * d3 (P.submatrix Fin.succ j.succAbove)
  co 0 + (co 1 + (co 2 + co 3))

private theorem dd_eq (P : M) : dd P = P.det := by
  have hd : ∀ Y, d3 Y = Y.det := fun Y => (det_fin_three Y).symm
  rw [det_succ_row_zero]
  simp only [dd, hd, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

private def sq (P : M) := mx P P
private def eighth (P : M) := sq (sq (sq P))
private def C := mx (mx (mx A B) B) A
private def D := mx (mx (mx B A) A) B

set_option maxHeartbeats 5000000 in
private theorem gap :
    dd (sq (eighth A) + mx (mx (mx C D) D) C +
        mx (mx (mx D C) C) D + sq (eighth B)) <
      dd (eighth A + eighth B) ^ 2 := by
  decide +kernel

private theorem eighth_eq (P : M) : eighth P = P ^ 8 := by
  simp only [eighth, sq, mx_eq, ← pow_two, ← pow_mul]
  rfl

private theorem gap_det :
    (A ^ 16 + (A * B * B * A) * (B * A * A * B) * (B * A * A * B) * (A * B * B * A) +
        (B * A * A * B) * (A * B * B * A) * (A * B * B * A) * (B * A * A * B) + B ^ 16).det <
    (A ^ 8 + B ^ 8).det ^ 2 := by
  have hs : ∀ P : M, sq (eighth P) = P ^ 16 := by
    intro P
    rw [sq, mx_eq, eighth_eq, ← pow_add]
  have h := gap
  rw [hs, hs, eighth_eq, eighth_eq] at h
  simpa only [C, D, mx_eq, dd_eq] using h

private def φ : M →+* N := (Int.castRingHom ℂ).mapMatrix

private theorem posA : (φ A).PosDef := by
  let d : Fin 4 → ℤ := ![10^34, 10^28, 10^22, 10^18]
  have h : φ A = Matrix.diagonal (fun i => (↑(d i) : ℂ)) := by
    ext i j
    change (↑((Matrix.diagonal d) i j) : ℂ) = _
    by_cases hij : i = j <;> simp [hij]
  rw [h]
  apply PosDef.diagonal
  intro i
  have hd : 0 < d i := by fin_cases i <;> decide +kernel
  exact_mod_cast hd

private theorem posB : (φ B).PosDef := by
  have h : φ (Fᵀ) = (φ F)ᴴ := by
    ext i j
    change (↑(F j i) : ℂ) = star (↑(F j i) : ℂ)
    simp
  rw [B, mx_eq, map_add, map_one, map_mul, h]
  exact PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)

private theorem det_re (P : M) : (φ P).det.re = (P.det : ℝ) := by
  rw [φ, ← RingHom.map_det]
  simp

private theorem sq_det_re (P : M) : ((φ P).det ^ 2).re = ((P.det ^ 2 : ℤ) : ℝ) := by
  rw [φ, ← RingHom.map_det, ← map_pow]
  exact Complex.intCast_re _

end DetExample

open DetExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224121.main) := by
  intro h
  have bad := (h 4 (φ A) (φ B) posA posB 1 (by decide)).2
  simp only [Nat.mul_one, pow_one, ← map_pow, ← map_mul, ← map_add,
    sq_det_re, det_re] at bad
  exact (not_le_of_gt gap_det) (by exact_mod_cast bad)
