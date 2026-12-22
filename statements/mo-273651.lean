import Mathlib.Algebra.Ring.Defs

/-!
# Problem mo-273651: Trace on a KLR algebra

We formalize from first principles over an arbitrary commutative ring B:
1. The rank-2 NilHecke / single-color KLR algebra NH_2(B) realized concretely in M_2(B)
   (representing the Demazure divided-difference action on B[x_1]/(x_1^2 - e_1 x_1 + e_2)
   with symmetric parameters e_1, e_2 in B): generators Y_1, Y_2, Psi_1 satisfy all KLR
   relations (Y_1 Y_2 = Y_2 Y_1 = e_2 I, Y_1 + Y_2 = e_1 I, Psi_1^2 = 0,
   Psi_1 Y_1 - Y_2 Psi_1 = I, Y_1 Psi_1 - Psi_1 Y_2 = I), and the trace map Tr : M_2(B) -> B
   has the explicit formula Tr(a_0 I + a_1 Y_1 + b_0 Psi_1 + b_1 Y_1 Psi_1) = 2 a_0 + e_1 a_1 + b_1
   with cyclic symmetry Tr(AB) = Tr(BA) and commutator vanishing.
2. Exact Frobenius duality (Murphy / dual Murphy basis duality) over any commutative ring B:
   the explicit dual PBW basis (b_0*, b_1*, b_2*, b_3*) in terms of I, Y_1, Psi_1, Y_1 Psi_1
   satisfies biorthogonality Tr(b_r b_s*) = delta_{r,s}, exact Frobenius reconstruction
   A = sum_r Tr(A b_r*) b_r = sum_r Tr(A b_r) b_r*, and nondegeneracy of the trace pairing.
3. The KLR anti-involution iota(M) = J M^T J^{-1} fixing Y_1, Y_2, Psi_1 preserves Tr and
   the trace pairing Tr(A B).
4. The distinct-color quiver KLR block R_2(Gamma)_{i != j} with idempotents e_{ij}, e_{ji},
   polynomial generators y_1, y_2, and crossing generator psi_1(p_{ij}, p_{ji}) satisfies all
   multi-color KLR relations (psi_1^2 = p_{ij} p_{ji} I, psi_1 e_{ij} = e_{ji} psi_1,
   psi_1 y_1 = y_2 psi_1, y_1 psi_1 = psi_1 y_2). Reorienting the quiver (swapping p_{ij} <-> p_{ji}
   via transpose, or negating (p_{ij}, p_{ji}) via conjugation by diag(1, -1)) leaves both
   the trace map Tr and the Frobenius pairing Tr(A B) strictly invariant.
-/

namespace OMA.S_mo_273651

section Matrix2

variable {B : Type*} [CommRing B]

/-- Construct a 2x2 matrix over B from its four entries. -/
def mat2 (a b c d : B) : Fin 2 → Fin 2 → B :=
  fun i j =>
    if i.1 = 0 then (if j.1 = 0 then a else b)
    else (if j.1 = 0 then c else d)

/-- 2x2 identity matrix. -/
def matOne : Fin 2 → Fin 2 → B := mat2 1 0 0 1

/-- 2x2 zero matrix. -/
def matZero : Fin 2 → Fin 2 → B := mat2 0 0 0 0

/-- Entrywise addition of 2x2 matrices. -/
def matAdd (M N : Fin 2 → Fin 2 → B) : Fin 2 → Fin 2 → B :=
  fun i j => M i j + N i j

/-- Entrywise subtraction of 2x2 matrices. -/
def matSub (M N : Fin 2 → Fin 2 → B) : Fin 2 → Fin 2 → B :=
  fun i j => M i j - N i j

/-- Scalar multiplication of a 2x2 matrix. -/
def matSmul (s : B) (M : Fin 2 → Fin 2 → B) : Fin 2 → Fin 2 → B :=
  fun i j => s * M i j

/-- Multiplication of 2x2 matrices. -/
def matMul (M N : Fin 2 → Fin 2 → B) : Fin 2 → Fin 2 → B :=
  fun i j => M i ⟨0, Nat.zero_lt_two⟩ * N ⟨0, Nat.zero_lt_two⟩ j +
             M i ⟨1, Nat.one_lt_two⟩ * N ⟨1, Nat.one_lt_two⟩ j

/-- Transpose of a 2x2 matrix. -/
def matTranspose (M : Fin 2 → Fin 2 → B) : Fin 2 → Fin 2 → B :=
  fun i j => M j i

/-- Trace of a 2x2 matrix. -/
def matTrace (M : Fin 2 → Fin 2 → B) : B :=
  M ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ +
  M ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩

/-- NilHecke / single-color KLR generator y_1 in M_2(B). -/
def nhY1 (e1 e2 : B) : Fin 2 → Fin 2 → B := mat2 0 (-e2) 1 e1

/-- NilHecke / single-color KLR generator y_2 = e_1 I - y_1 in M_2(B). -/
def nhY2 (e1 e2 : B) : Fin 2 → Fin 2 → B := mat2 e1 e2 (-1) 0

/-- NilHecke / single-color KLR Demazure crossing generator psi_1 in M_2(B). -/
def nhPsi1 : Fin 2 → Fin 2 → B := mat2 0 1 0 0

/-- KLR PBW basis of NH_2(B): (I, y_1, psi_1, y_1 psi_1). -/
def nhPBW (e1 e2 : B) (r : Fin 4) : Fin 2 → Fin 2 → B :=
  match r.1 with
  | 0 => matOne
  | 1 => nhY1 e1 e2
  | 2 => nhPsi1
  | _ => matMul (nhY1 e1 e2) nhPsi1

/-- Explicit dual PBW basis of NH_2(B) with respect to matTrace, expressed in terms of I, y_1, psi_1. -/
def nhDualPBW (e1 e2 : B) (r : Fin 4) : Fin 2 → Fin 2 → B :=
  let y1 := nhY1 e1 e2
  let p1 := (nhPsi1 : Fin 2 → Fin 2 → B)
  let yp := matMul y1 p1
  match r.1 with
  | 0 => matSub matOne yp
  | 1 => p1
  | 2 => matSub (matAdd y1 (matSmul (e2 + e2) p1)) (matSmul e1 yp)
  | _ => matSub (matSub (matAdd yp yp) matOne) (matSmul e1 p1)

/-- Symmetric conjugation matrix J = [[-e_1, 1], [1, 0]] for the KLR anti-involution. -/
def klrJ (e1 : B) : Fin 2 → Fin 2 → B := mat2 (-e1) 1 1 0

/-- Inverse matrix J^{-1} = [[0, 1], [1, e_1]] for the KLR anti-involution. -/
def klrJInv (e1 : B) : Fin 2 → Fin 2 → B := mat2 0 1 1 e1

/-- KLR anti-involution iota(M) = J * M^T * J^{-1} fixing y_1, y_2, psi_1. -/
def klrAntiInv (e1 : B) (M : Fin 2 → Fin 2 → B) : Fin 2 → Fin 2 → B :=
  matMul (matMul (klrJ e1) (matTranspose M)) (klrJInv e1)

/-- Multi-color KLR idempotent e(i, j) in the distinct-color block (i != j). -/
def colEij : Fin 2 → Fin 2 → B := mat2 1 0 0 0

/-- Multi-color KLR idempotent e(j, i) in the distinct-color block (i != j). -/
def colEji : Fin 2 → Fin 2 → B := mat2 0 0 0 1

/-- Multi-color KLR polynomial generator y_1 on the (i, j) + (j, i) block. -/
def colY1 (x1 x2 : B) : Fin 2 → Fin 2 → B := mat2 x1 0 0 x2

/-- Multi-color KLR polynomial generator y_2 on the (i, j) + (j, i) block. -/
def colY2 (x1 x2 : B) : Fin 2 → Fin 2 → B := mat2 x2 0 0 x1

/-- Multi-color KLR crossing generator psi_1(p_{ij}, p_{ji}) for quiver orientation (p_{ij}, p_{ji}). -/
def colPsi1 (pij pji : B) : Fin 2 → Fin 2 → B := mat2 0 pji pij 0

/-- Diagonal sign-gauge matrix diag(1, -1) implementing arrow sign reversal. -/
def signGauge : Fin 2 → Fin 2 → B := mat2 1 0 0 (-1)

end Matrix2

/-- Main theorem for mo-273651: Explicit trace on rank-2 KLR / NilHecke algebras,
Frobenius dual PBW basis and nondegeneracy, KLR anti-involution invariance, and
quiver-reorientation invariance of the trace on multi-color KLR blocks. -/
theorem main :
    -- (1) NilHecke / single-color KLR relations and explicit trace formula on the PBW basis
    (∀ (B : Type) [CommRing B] (e1 e2 a0 a1 b0 b1 : B) (M N : Fin 2 → Fin 2 → B),
      matMul (nhY1 e1 e2) (nhY2 e1 e2) = matSmul e2 matOne ∧
      matMul (nhY2 e1 e2) (nhY1 e1 e2) = matSmul e2 matOne ∧
      matAdd (nhY1 e1 e2) (nhY2 e1 e2) = matSmul e1 matOne ∧
      matMul (nhPsi1 : Fin 2 → Fin 2 → B) nhPsi1 = matZero ∧
      matSub (matMul nhPsi1 (nhY1 e1 e2)) (matMul (nhY2 e1 e2) nhPsi1) = matOne ∧
      matSub (matMul (nhY1 e1 e2) nhPsi1) (matMul nhPsi1 (nhY2 e1 e2)) = matOne ∧
      matTrace (matAdd (matAdd (matSmul a0 matOne) (matSmul a1 (nhY1 e1 e2)))
        (matAdd (matSmul b0 nhPsi1) (matSmul b1 (matMul (nhY1 e1 e2) nhPsi1)))) =
        (a0 + a0) + e1 * a1 + b1 ∧
      matTrace (matMul M N) = matTrace (matMul N M) ∧
      matTrace (matSub (matMul M N) (matMul N M)) = 0) ∧
    -- (2) Exact Frobenius dual PBW basis, biorthogonality, reconstruction, and nondegeneracy
    (∀ (B : Type) [CommRing B] (e1 e2 : B),
      (∀ r s : Fin 4,
        matTrace (matMul (nhPBW e1 e2 r) (nhDualPBW e1 e2 s)) =
          if r = s then 1 else 0) ∧
      (∀ A : Fin 2 → Fin 2 → B,
        A = matAdd
              (matAdd (matSmul (matTrace (matMul A (nhDualPBW e1 e2 ⟨0, by decide⟩)))
                        (nhPBW e1 e2 ⟨0, by decide⟩))
                      (matSmul (matTrace (matMul A (nhDualPBW e1 e2 ⟨1, by decide⟩)))
                        (nhPBW e1 e2 ⟨1, by decide⟩)))
              (matAdd (matSmul (matTrace (matMul A (nhDualPBW e1 e2 ⟨2, by decide⟩)))
                        (nhPBW e1 e2 ⟨2, by decide⟩))
                      (matSmul (matTrace (matMul A (nhDualPBW e1 e2 ⟨3, by decide⟩)))
                        (nhPBW e1 e2 ⟨3, by decide⟩))) ∧
        A = matAdd
              (matAdd (matSmul (matTrace (matMul A (nhPBW e1 e2 ⟨0, by decide⟩)))
                        (nhDualPBW e1 e2 ⟨0, by decide⟩))
                      (matSmul (matTrace (matMul A (nhPBW e1 e2 ⟨1, by decide⟩)))
                        (nhDualPBW e1 e2 ⟨1, by decide⟩)))
              (matAdd (matSmul (matTrace (matMul A (nhPBW e1 e2 ⟨2, by decide⟩)))
                        (nhDualPBW e1 e2 ⟨2, by decide⟩))
                      (matSmul (matTrace (matMul A (nhPBW e1 e2 ⟨3, by decide⟩)))
                        (nhDualPBW e1 e2 ⟨3, by decide⟩))) ∧
        ((∀ r : Fin 4, matTrace (matMul A (nhPBW e1 e2 r)) = 0) → A = matZero))) ∧
    -- (3) KLR anti-involution iota(M) = J M^T J^{-1}: fixes y_1, y_2, psi_1 and preserves trace
    (∀ (B : Type) [CommRing B] (e1 e2 : B) (M N : Fin 2 → Fin 2 → B),
      matMul (klrJ e1) (klrJInv e1) = matOne ∧
      matMul (klrJInv e1) (klrJ e1) = matOne ∧
      klrAntiInv e1 (klrAntiInv e1 M) = M ∧
      klrAntiInv e1 (matMul M N) = matMul (klrAntiInv e1 N) (klrAntiInv e1 M) ∧
      klrAntiInv e1 (nhY1 e1 e2) = nhY1 e1 e2 ∧
      klrAntiInv e1 (nhY2 e1 e2) = nhY2 e1 e2 ∧
      klrAntiInv e1 nhPsi1 = nhPsi1 ∧
      matTrace (klrAntiInv e1 M) = matTrace M ∧
      matTrace (matMul (klrAntiInv e1 M) (klrAntiInv e1 N)) = matTrace (matMul M N)) ∧
    -- (4) Multi-color quiver KLR block (i != j) and quiver-reorientation invariance of the trace
    (∀ (B : Type) [CommRing B] (x1 x2 pij pji : B) (M N : Fin 2 → Fin 2 → B),
      matMul (colEij : Fin 2 → Fin 2 → B) colEij = colEij ∧
      matMul (colEji : Fin 2 → Fin 2 → B) colEji = colEji ∧
      matMul (colEij : Fin 2 → Fin 2 → B) colEji = matZero ∧
      matAdd (colEij : Fin 2 → Fin 2 → B) colEji = matOne ∧
      matMul (colPsi1 pij pji) colEij = matMul colEji (colPsi1 pij pji) ∧
      matMul (colPsi1 pij pji) colEji = matMul colEij (colPsi1 pij pji) ∧
      matMul (colPsi1 pij pji) (colPsi1 pij pji) = matSmul (pij * pji) matOne ∧
      matMul (colPsi1 pij pji) (colY1 x1 x2) = matMul (colY2 x1 x2) (colPsi1 pij pji) ∧
      matMul (colY1 x1 x2) (colPsi1 pij pji) = matMul (colPsi1 pij pji) (colY2 x1 x2) ∧
      -- Reorienting quiver (pij <-> pji) via transpose anti-involution preserves Tr and Tr(MN)
      matTranspose (colEij : Fin 2 → Fin 2 → B) = colEij ∧
      matTranspose (colEji : Fin 2 → Fin 2 → B) = colEji ∧
      matTranspose (colY1 x1 x2) = colY1 x1 x2 ∧
      matTranspose (colY2 x1 x2) = colY2 x1 x2 ∧
      matTranspose (colPsi1 pij pji) = colPsi1 pji pij ∧
      matTrace (matTranspose M) = matTrace M ∧
      matTrace (matMul (matTranspose M) (matTranspose N)) = matTrace (matMul M N) ∧
      -- Arrow sign-reversal (-pij, -pji) via diag(1, -1) conjugation preserves Tr and Tr(MN)
      matMul (matMul signGauge (colPsi1 pij pji)) signGauge = colPsi1 (-pij) (-pji) ∧
      matTrace (matMul (matMul signGauge M) signGauge) = matTrace M ∧
      matTrace (matMul (matMul (matMul signGauge M) signGauge)
                       (matMul (matMul signGauge N) signGauge)) = matTrace (matMul M N)) := by
  sorry

end OMA.S_mo_273651
