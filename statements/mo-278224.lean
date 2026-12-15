import Mathlib.Logic.Basic

namespace OMA.S_mo_278224

/-!
# Clebsch-Gordan Coefficients of SO(5) (mo-278224)

First-principles formalization of the Lie algebra `so(5) ≅ sp(4)` (type `B_2 ≅ C_2`),
its Chevalley-Serre presentation, tensor-product closure, quadratic Casimir operator,
`SO(5) ⊃ SO(4) ≅ sl_2^(L) ⊕ sl_2^(R)` branching, explicit Clebsch-Gordan intertwiners
with orthogonality, completeness, and Racah-Wigner isoscalar factorization, inner
weight multiplicity 2 in the adjoint representation `V(2,0)`, and constructive proof
of outer multiplicity >= 2 in `Hom_{so(5)}(V(2,0) ⊗ V(1,1), V(1,1))`.
-/

/-- Rectangular integer matrix (`m` rows, `n` columns). -/
abbrev RectMat (m n : Nat) := Fin m → Fin n → Int

/-- Square integer matrix of size `n × n`. -/
abbrev Mat (n : Nat) := RectMat n n

/-- Integer sum over `Fin n`. -/
def finSum (n : Nat) (f : Fin n → Int) : Int :=
  Fin.foldl n (fun acc i => acc + f i) 0

/-- Matrix addition. -/
def matAdd {m n : Nat} (A B : RectMat m n) : RectMat m n :=
  fun i j => A i j + B i j

/-- Matrix subtraction. -/
def matSub {m n : Nat} (A B : RectMat m n) : RectMat m n :=
  fun i j => A i j - B i j

/-- Scalar multiplication on matrices. -/
def matScale {m n : Nat} (c : Int) (A : RectMat m n) : RectMat m n :=
  fun i j => c * A i j

/-- Zero matrix. -/
def matZero (m n : Nat) : RectMat m n :=
  fun _ _ => 0

/-- Identity matrix. -/
def matId (n : Nat) : Mat n :=
  fun i j => if i = j then 1 else 0

/-- Matrix multiplication. -/
def matMul {m k n : Nat} (A : RectMat m k) (B : RectMat k n) : RectMat m n :=
  fun i j => finSum k (fun r => A i r * B r j)

/-- Matrix transpose. -/
def matTrans {m n : Nat} (A : RectMat m n) : RectMat n m :=
  fun i j => A j i

/-- Lie bracket (commutator) of square matrices. -/
def matComm {n : Nat} (A B : Mat n) : Mat n :=
  matSub (matMul A B) (matMul B A)

/-- Matrix trace. -/
def matTr {n : Nat} (A : Mat n) : Int :=
  finSum n (fun i => A i i)

/-- Matrix-vector product. -/
def matVec {m n : Nat} (A : RectMat m n) (v : Fin n → Int) : Fin m → Int :=
  fun i => finSum n (fun j => A i j * v j)

/-- Standard basis vector `e_k` in `Z^n`. -/
def basisVec {n : Nat} (k : Fin n) : Fin n → Int :=
  fun i => if i = k then 1 else 0

/-- Entrywise matrix equality. -/
def matEq {m n : Nat} (A B : RectMat m n) : Prop :=
  ∀ i j, A i j = B i j

/-- Kronecker product `A ⊗ B` indexed on `Fin (m * n)` via `(i / n, i % n)`. -/
def matKron {m n : Nat} (A : Mat m) (B : Mat n) : Mat (m * n) :=
  fun p q =>
    if hn : 0 < n then
      A ⟨p.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ p.isLt)⟩
        ⟨q.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ q.isLt)⟩ *
      B ⟨p.val % n, Nat.mod_lt _ hn⟩ ⟨q.val % n, Nat.mod_lt _ hn⟩
    else 0

/-- Kronecker sum `A ⊗ I_n + I_m ⊗ B` (Lie algebra tensor product action). -/
def matKronSum {m n : Nat} (A : Mat m) (B : Mat n) : Mat (m * n) :=
  matAdd (matKron A (matId n)) (matKron (matId m) B)

/-- Chevalley presentation data of a representation of `so(5) ≅ sp(4)`. -/
structure B2Rep (n : Nat) where
  e1 : Mat n
  f1 : Mat n
  h1 : Mat n
  e2 : Mat n
  f2 : Mat n
  h2 : Mat n

/-- Full Chevalley-Serre defining relations for `so(5) ≅ sp(4)`
    with Cartan matrix `[[2, -2], [-1, 2]]` (`[h1, e2] = -2 e2`, `[h2, e1] = -e1`). -/
structure IsB2Rep {n : Nat} (R : B2Rep n) : Prop where
  h1_h2 : matEq (matComm R.h1 R.h2) (matZero n n)
  e1_f1 : matEq (matComm R.e1 R.f1) R.h1
  e2_f2 : matEq (matComm R.e2 R.f2) R.h2
  e1_f2 : matEq (matComm R.e1 R.f2) (matZero n n)
  e2_f1 : matEq (matComm R.e2 R.f1) (matZero n n)
  h1_e1 : matEq (matComm R.h1 R.e1) (matScale 2 R.e1)
  h1_f1 : matEq (matComm R.h1 R.f1) (matScale (-2) R.f1)
  h1_e2 : matEq (matComm R.h1 R.e2) (matScale (-2) R.e2)
  h1_f2 : matEq (matComm R.h1 R.f2) (matScale 2 R.f2)
  h2_e2 : matEq (matComm R.h2 R.e2) (matScale 2 R.e2)
  h2_f2 : matEq (matComm R.h2 R.f2) (matScale (-2) R.f2)
  h2_e1 : matEq (matComm R.h2 R.e1) (matScale (-1) R.e1)
  h2_f1 : matEq (matComm R.h2 R.f1) R.f1
  serre_e12 : matEq (matComm R.e1 (matComm R.e1 (matComm R.e1 R.e2))) (matZero n n)
  serre_f12 : matEq (matComm R.f1 (matComm R.f1 (matComm R.f1 R.f2))) (matZero n n)
  serre_e21 : matEq (matComm R.e2 (matComm R.e2 R.e1)) (matZero n n)
  serre_f21 : matEq (matComm R.f2 (matComm R.f2 R.f1)) (matZero n n)

/-- Tensor product of two `so(5)` representations. -/
def b2Tensor {m n : Nat} (R1 : B2Rep m) (R2 : B2Rep n) : B2Rep (m * n) where
  e1 := matKronSum R1.e1 R2.e1
  f1 := matKronSum R1.f1 R2.f1
  h1 := matKronSum R1.h1 R2.h1
  e2 := matKronSum R1.e2 R2.e2
  f2 := matKronSum R1.f2 R2.f2
  h2 := matKronSum R1.h2 R2.h2

/-- `so(5)`-equivariant intertwiner `T : Z^m → Z^n` (`T * R1(X) = R2(X) * T`). -/
structure IsB2Intertwiner {m n : Nat} (R1 : B2Rep m) (R2 : B2Rep n) (T : RectMat n m) : Prop where
  comm_e1 : matEq (matMul T R1.e1) (matMul R2.e1 T)
  comm_f1 : matEq (matMul T R1.f1) (matMul R2.f1 T)
  comm_h1 : matEq (matMul T R1.h1) (matMul R2.h1 T)
  comm_e2 : matEq (matMul T R1.e2) (matMul R2.e2 T)
  comm_f2 : matEq (matMul T R1.f2) (matMul R2.f2 T)
  comm_h2 : matEq (matMul T R1.h2) (matMul R2.h2 T)

/-- Integer-normalized quadratic Casimir operator `2 * C_2` of `so(5)`
    with zero divisions: `e3 = [e1, e2]`, `2*e4 = [e1, e3]`. -/
def b2Casimir2 {n : Nat} (R : B2Rep n) : Mat n :=
  let e3 := matComm R.e1 R.e2
  let f3 := matComm R.f2 R.f1
  let e4x2 := matComm R.e1 e3
  let f4x2 := matComm f3 R.f1
  let cartan := matAdd (matMul R.h1 R.h1)
    (matAdd (matScale 2 (matMul R.h1 R.h2)) (matScale 2 (matMul R.h2 R.h2)))
  let r1 := matAdd (matMul R.e1 R.f1) (matMul R.f1 R.e1)
  let r2 := matAdd (matMul R.e2 R.f2) (matMul R.f2 R.e2)
  let r3 := matAdd (matMul e3 f3) (matMul f3 e3)
  let r4 := matAdd (matMul e4x2 f4x2) (matMul f4x2 e4x2)
  matAdd (matScale 2 cartan)
    (matAdd (matScale 2 r1) (matAdd (matScale 4 r2) (matAdd (matScale 2 r3) r4)))

/-- `so(4) ≅ sl_2^(L) ⊕ sl_2^(R)` subalgebra data embedded inside `so(5)` via the
    orthogonal long roots `alpha_2` and `2*alpha_1 + alpha_2` (with `eR2 = 2*E_R`, `fR2 = 2*F_R`). -/
structure SO4Subalgebra (n : Nat) where
  eL : Mat n
  fL : Mat n
  hL : Mat n
  eR2 : Mat n
  fR2 : Mat n
  hR : Mat n

/-- Canonical `so(4)` subalgebra extracted from any `B2Rep`. -/
def so4Subalgebra {n : Nat} (R : B2Rep n) : SO4Subalgebra n where
  eL := R.e2
  fL := R.f2
  hL := R.h2
  eR2 := matComm R.e1 (matComm R.e1 R.e2)
  fR2 := matComm (matComm R.f2 R.f1) R.f1
  hR := matAdd R.h1 R.h2

/-- Exact `sl_2^(L) ⊕ sl_2^(R)` commutation relations (in integer scaling `eR2 = 2*E_R`, `fR2 = 2*F_R`). -/
structure IsSO4Subalgebra {n : Nat} (S : SO4Subalgebra n) : Prop where
  l_ef : matEq (matComm S.eL S.fL) S.hL
  l_he : matEq (matComm S.hL S.eL) (matScale 2 S.eL)
  l_hf : matEq (matComm S.hL S.fL) (matScale (-2) S.fL)
  r_ef : matEq (matComm S.eR2 S.fR2) (matScale 4 S.hR)
  r_he : matEq (matComm S.hR S.eR2) (matScale 2 S.eR2)
  r_hf : matEq (matComm S.hR S.fR2) (matScale (-2) S.fR2)
  comm_ee : matEq (matComm S.eL S.eR2) (matZero n n)
  comm_ef : matEq (matComm S.eL S.fR2) (matZero n n)
  comm_eh : matEq (matComm S.eL S.hR) (matZero n n)
  comm_fe : matEq (matComm S.fL S.eR2) (matZero n n)
  comm_ff : matEq (matComm S.fL S.fR2) (matZero n n)
  comm_fh : matEq (matComm S.fL S.hR) (matZero n n)
  comm_he : matEq (matComm S.hL S.eR2) (matZero n n)
  comm_hf : matEq (matComm S.hL S.fR2) (matZero n n)
  comm_hh : matEq (matComm S.hL S.hR) (matZero n n)

/-- Left `sl_2` quadratic Casimir `4 * j_L(j_L + 1) = H_L^2 + 2(E_L F_L + F_L E_L)`. -/
def so4CasimirL {n : Nat} (S : SO4Subalgebra n) : Mat n :=
  matAdd (matMul S.hL S.hL) (matScale 2 (matAdd (matMul S.eL S.fL) (matMul S.fL S.eL)))

/-- Right `sl_2` quadratic Casimir `8 * j_R(j_R + 1) = 2 * H_R^2 + (eR2 fR2 + fR2 eR2)`. -/
def so4CasimirR2 {n : Nat} (S : SO4Subalgebra n) : Mat n :=
  matAdd (matScale 2 (matMul S.hR S.hR)) (matAdd (matMul S.eR2 S.fR2) (matMul S.fR2 S.eR2))

/-- Trivial 1-dimensional representation `V(0,0)`. -/
def trivRep : B2Rep 1 where
  e1 := matZero 1 1
  f1 := matZero 1 1
  h1 := matZero 1 1
  e2 := matZero 1 1
  f2 := matZero 1 1
  h2 := matZero 1 1

/-- Fundamental 4-dimensional spinor representation `V(1,0)` of `so(5) ≅ sp(4)`. -/
def sp4Rep : B2Rep 4 where
  e1 i j := if (i.val == 0 && j.val == 1) then 1 else if (i.val == 2 && j.val == 3) then -1 else 0
  f1 i j := if (i.val == 1 && j.val == 0) then 1 else if (i.val == 3 && j.val == 2) then -1 else 0
  h1 i j := if i = j then (if i.val == 0 || i.val == 2 then 1 else -1) else 0
  e2 i j := if (i.val == 1 && j.val == 2) then 1 else 0
  f2 i j := if (i.val == 2 && j.val == 1) then 1 else 0
  h2 i j := if i = j then (if i.val == 1 then 1 else if i.val == 2 then -1 else 0) else 0

/-- Fundamental 5-dimensional vector representation `V(0,1)` of `so(5)`. -/
def so5VecRep : B2Rep 5 where
  e1 i j := if (i.val == 1 && j.val == 2) then -2 else if (i.val == 2 && j.val == 3) then 1 else 0
  f1 i j := if (i.val == 2 && j.val == 1) then -1 else if (i.val == 3 && j.val == 2) then 2 else 0
  h1 i j := if i = j then (if i.val == 1 then 2 else if i.val == 3 then -2 else 0) else 0
  e2 i j := if (i.val == 0 && j.val == 1) || (i.val == 3 && j.val == 4) then 1 else 0
  f2 i j := if (i.val == 1 && j.val == 0) || (i.val == 4 && j.val == 3) then 1 else 0
  h2 i j :=
    if i = j then
      (if i.val == 0 || i.val == 3 then 1 else if i.val == 1 || i.val == 4 then -1 else 0)
    else 0

/-- 10-dimensional adjoint representation `V(2,0) ≅ so(5) ≅ Sym^2(V(1,0))`. -/
def so5AdjRep : B2Rep 10 where
  e1 i j :=
    match i.val, j.val with
    | 0, 1 => 2 | 1, 3 => 1 | 2, 4 => -1 | 2, 5 => 1
    | 4, 6 => 1 | 5, 6 => -1 | 7, 8 => -2 | 8, 9 => -1
    | _, _ => 0
  f1 i j :=
    match i.val, j.val with
    | 1, 0 => 1 | 3, 1 => 2 | 4, 2 => -1 | 5, 2 => 1
    | 6, 4 => 1 | 6, 5 => -1 | 8, 7 => -1 | 9, 8 => -2
    | _, _ => 0
  h1 i j :=
    if i = j then
      match i.val with
      | 0 | 2 | 7 => 2 | 3 | 6 | 9 => -2 | _ => 0
    else 0
  e2 i j :=
    match i.val, j.val with
    | 1, 2 => 1 | 3, 5 => 2 | 5, 7 => 1 | 6, 8 => 1
    | _, _ => 0
  f2 i j :=
    match i.val, j.val with
    | 2, 1 => 1 | 5, 3 => 1 | 7, 5 => 2 | 8, 6 => 1
    | _, _ => 0
  h2 i j :=
    if i = j then
      match i.val with
      | 1 | 6 => 1 | 2 | 8 => -1 | 3 => 2 | 7 => -2 | _ => 0
    else 0

/-- Expected `(4*j_L(j_L+1), 8*j_R(j_R+1))` SO(4) branching labels on `V(1,0) = Z^4`. -/
def sp4SO4Labels (i : Fin 4) : Int × Int :=
  match i.val with
  | 0 | 3 => (0, 6)
  | _ => (3, 0)

/-- Expected `(4*j_L(j_L+1), 8*j_R(j_R+1))` SO(4) branching labels on `V(0,1) = Z^5`. -/
def so5VecSO4Labels (i : Fin 5) : Int × Int :=
  match i.val with
  | 2 => (0, 0)
  | _ => (3, 6)

/-- Expected `(4*j_L(j_L+1), 8*j_R(j_R+1))` SO(4) branching labels on `V(2,0) = Z^10`. -/
def so5AdjSO4Labels (i : Fin 10) : Int × Int :=
  match i.val with
  | 0 | 4 | 9 => (0, 16)
  | 3 | 5 | 7 => (8, 0)
  | _ => (3, 6)

/-- Explicit CG projection matrix `V(1,0) ⊗ V(1,0) → V(2,0)` (`10 × 16`). -/
def cgSpinAdj : RectMat 10 16 := fun r c =>
  let a := c.val / 4
  let b := c.val % 4
  match r.val with
  | 0 => if a == 0 && b == 0 then 1 else 0
  | 1 => if (a == 0 && b == 1) || (a == 1 && b == 0) then 1 else 0
  | 2 => if (a == 0 && b == 2) || (a == 2 && b == 0) then 1 else 0
  | 3 => if a == 1 && b == 1 then 1 else 0
  | 4 => if (a == 0 && b == 3) || (a == 3 && b == 0) then 1 else 0
  | 5 => if (a == 1 && b == 2) || (a == 2 && b == 1) then 1 else 0
  | 6 => if (a == 1 && b == 3) || (a == 3 && b == 1) then 1 else 0
  | 7 => if a == 2 && b == 2 then 1 else 0
  | 8 => if (a == 2 && b == 3) || (a == 3 && b == 2) then 1 else 0
  | 9 => if a == 3 && b == 3 then 1 else 0
  | _ => 0

/-- Explicit CG projection matrix `V(1,0) ⊗ V(1,0) → V(0,1)` (`5 × 16`). -/
def cgSpinVec : RectMat 5 16 := fun r c =>
  let a := c.val / 4
  let b := c.val % 4
  match r.val with
  | 0 => if a == 0 && b == 1 then 1 else if a == 1 && b == 0 then -1 else 0
  | 1 => if a == 0 && b == 2 then 1 else if a == 2 && b == 0 then -1 else 0
  | 2 =>
    if a == 0 && b == 3 then 1 else if a == 3 && b == 0 then -1
    else if a == 1 && b == 2 then -1 else if a == 2 && b == 1 then 1 else 0
  | 3 => if a == 1 && b == 3 then 1 else if a == 3 && b == 1 then -1 else 0
  | 4 => if a == 2 && b == 3 then 1 else if a == 3 && b == 2 then -1 else 0
  | _ => 0

/-- Explicit CG projection matrix `V(1,0) ⊗ V(1,0) → V(0,0)` (`1 × 16`). -/
def cgSpinTriv : RectMat 1 16 := fun _ c =>
  let a := c.val / 4
  let b := c.val % 4
  if a == 0 && b == 3 then 1 else if a == 3 && b == 0 then -1
  else if a == 1 && b == 2 then 1 else if a == 2 && b == 1 then -1 else 0

/-- Diagonal Gram norms for `cgSpinAdj`, `cgSpinVec`, `cgSpinTriv` (exact squared lengths). -/
def cgSpinAdjNorm (r : Fin 10) : Int :=
  match r.val with | 0 | 3 | 7 | 9 => 1 | _ => 2

def cgSpinVecNorm (r : Fin 5) : Int :=
  match r.val with | 2 => 4 | _ => 2

/-- Diagonal integer weight matrix for CG completeness (`4 * D^{-1}`). -/
def diagMat {n : Nat} (d : Fin n → Int) : Mat n :=
  fun i j => if i = j then d i else 0

/-- `SU(2)` spin-1/2 singlet CG coefficient on `(0, 3)` vs `(1, 2)` pairs. -/
def su2SingletR (c : Fin 16) : Int :=
  let a := c.val / 4
  let b := c.val % 4
  if a == 0 && b == 3 then 1 else if a == 3 && b == 0 then -1 else 0

def su2SingletL (c : Fin 16) : Int :=
  let a := c.val / 4
  let b := c.val % 4
  if a == 1 && b == 2 then 1 else if a == 2 && b == 1 then -1 else 0

/-- Explicit CG injection `V(2,0) ↪ V(0,1) ⊗ V(0,1)` (`25 × 10`). -/
def cgAdjInVec2 : RectMat 25 10 := fun p k =>
  let a := p.val / 5
  let b := p.val % 5
  match k.val with
  | 0 => if a == 0 && b == 1 then 1 else if a == 1 && b == 0 then -1 else 0
  | 1 => if a == 0 && b == 2 then -1 else if a == 2 && b == 0 then 1 else 0
  | 2 => if a == 1 && b == 2 then -1 else if a == 2 && b == 1 then 1 else 0
  | 3 => if a == 0 && b == 3 then -1 else if a == 3 && b == 0 then 1 else 0
  | 4 =>
    if a == 0 && b == 4 then -1 else if a == 4 && b == 0 then 1
    else if a == 1 && b == 3 then 1 else if a == 3 && b == 1 then -1 else 0
  | 5 =>
    if a == 0 && b == 4 then -1 else if a == 4 && b == 0 then 1
    else if a == 1 && b == 3 then -1 else if a == 3 && b == 1 then 1 else 0
  | 6 => if a == 2 && b == 3 then -1 else if a == 3 && b == 2 then 1 else 0
  | 7 => if a == 1 && b == 4 then -1 else if a == 4 && b == 1 then 1 else 0
  | 8 => if a == 2 && b == 4 then -1 else if a == 4 && b == 2 then 1 else 0
  | 9 => if a == 3 && b == 4 then 1 else if a == 4 && b == 3 then -1 else 0
  | _ => 0

/-- Explicit `so(5)`-invariant inner product `V(0,1) ⊗ V(0,1) → V(0,0)` (`1 × 25`). -/
def cgVecTriv : RectMat 1 25 := fun _ p =>
  let a := p.val / 5
  let b := p.val % 5
  if (a == 0 && b == 4) || (a == 4 && b == 0) then 1
  else if (a == 1 && b == 3) || (a == 3 && b == 1) then -1
  else if a == 2 && b == 2 then -2
  else 0

/-- Scaled Chevalley basis `2 * B_k` of `so(5)` in any representation `R`, aligned with `so5AdjRep`. -/
def b2AdjBasisX2 {n : Nat} (R : B2Rep n) (k : Fin 10) : Mat n :=
  let e3 := matComm R.e1 R.e2
  let f3 := matComm R.f2 R.f1
  let e4x2 := matComm R.e1 e3
  let f4x2 := matComm f3 R.f1
  match k.val with
  | 0 => matScale (-1) e4x2
  | 1 => matScale (-2) e3
  | 2 => matScale 2 R.e1
  | 3 => matScale (-2) R.e2
  | 4 => matScale 2 (matAdd R.h1 R.h2)
  | 5 => matScale 2 R.h2
  | 6 => matScale 2 R.f1
  | 7 => matScale 2 R.f2
  | 8 => matScale 2 f3
  | 9 => f4x2
  | _ => matZero n n

/-- Linear action `v ↦ ∑_k v_k (2 * B_k)` of `v ∈ V(2,0)` on any `B2Rep`. -/
def b2AdjActionX2 {n : Nat} (R : B2Rep n) (v : Fin 10 → Int) : Mat n :=
  fun i j => finSum 10 (fun k => v k * b2AdjBasisX2 R k i j)

/-- Exact integer-scaled `so(5)`-equivariant projector `Q_16 = 2*C_2 - 10*I_20` onto `V(1,1) ⊂ V(0,1) ⊗ V(1,0)`. -/
def projV11 : Mat 20 :=
  matSub (b2Casimir2 (b2Tensor so5VecRep sp4Rep)) (matScale 10 (matId 20))

/-- First explicit `so(5)`-equivariant map `V(2,0) → End(V(1,1))`: acts on the `V(0,1)` factor. -/
def outerMultMap1 (v : Fin 10 → Int) : Mat 20 :=
  matMul (matMul projV11 (matKron (b2AdjActionX2 so5VecRep v) (matId 4))) projV11

/-- Second explicit `so(5)`-equivariant map `V(2,0) → End(V(1,1))`: acts on the `V(1,0)` factor. -/
def outerMultMap2 (v : Fin 10 → Int) : Mat 20 :=
  matMul (matMul projV11 (matKron (matId 5) (b2AdjActionX2 sp4Rep v))) projV11

/-- Adjoint equivariance of a linear map `Psi : V(2,0) → Mat n` with respect to `R : B2Rep n`. -/
def IsAdjIntertwiner {n : Nat} (R : B2Rep n) (Psi : (Fin 10 → Int) → Mat n) : Prop :=
  ∀ v : Fin 10 → Int,
    matEq (matComm R.e1 (Psi v)) (Psi (matVec so5AdjRep.e1 v)) ∧
    matEq (matComm R.f1 (Psi v)) (Psi (matVec so5AdjRep.f1 v)) ∧
    matEq (matComm R.h1 (Psi v)) (Psi (matVec so5AdjRep.h1 v)) ∧
    matEq (matComm R.e2 (Psi v)) (Psi (matVec so5AdjRep.e2 v)) ∧
    matEq (matComm R.f2 (Psi v)) (Psi (matVec so5AdjRep.f2 v)) ∧
    matEq (matComm R.h2 (Psi v)) (Psi (matVec so5AdjRep.h2 v))

theorem main :
    -- (1) General tensor-product closure of Chevalley-Serre representations of so(5),
    --     exact realizations of V(1,0), V(0,1), V(2,0), Casimir eigenvalues, and
    --     inner weight-0 multiplicity 2 in the adjoint representation V(2,0).
    (∀ (m n : Nat) (R1 : B2Rep m) (R2 : B2Rep n),
      IsB2Rep R1 → IsB2Rep R2 → IsB2Rep (b2Tensor R1 R2)) ∧
    IsB2Rep sp4Rep ∧
    IsB2Rep so5VecRep ∧
    IsB2Rep so5AdjRep ∧
    matEq (b2Casimir2 sp4Rep) (matScale 10 (matId 4)) ∧
    matEq (b2Casimir2 so5VecRep) (matScale 16 (matId 5)) ∧
    matEq (b2Casimir2 so5AdjRep) (matScale 24 (matId 10)) ∧
    (∀ v : Fin 10 → Int,
      (∀ i, matVec so5AdjRep.h1 v i = 0 ∧ matVec so5AdjRep.h2 v i = 0) ↔
      ∃ a b : Int, ∀ i, v i = a * basisVec (4 : Fin 10) i + b * basisVec (5 : Fin 10) i) ∧
    (∀ i j : Fin 4, (sp4Rep.h1 i i = sp4Rep.h1 j j ∧ sp4Rep.h2 i i = sp4Rep.h2 j j) → i = j) ∧
    (∀ i j : Fin 5, (so5VecRep.h1 i i = so5VecRep.h1 j j ∧ so5VecRep.h2 i i = so5VecRep.h2 j j) → i = j) ∧
    -- (2) SO(5) ⊃ SO(4) ≅ sl_2^(L) ⊕ sl_2^(R) subalgebra relations and exact diagonal branching
    --     V(1,0) → (0,1/2) ⊕ (1/2,0), V(0,1) → (1/2,1/2) ⊕ (0,0), V(2,0) → (0,1) ⊕ (1,0) ⊕ (1/2,1/2).
    IsSO4Subalgebra (so4Subalgebra sp4Rep) ∧
    IsSO4Subalgebra (so4Subalgebra so5VecRep) ∧
    IsSO4Subalgebra (so4Subalgebra so5AdjRep) ∧
    matEq (so4CasimirL (so4Subalgebra sp4Rep)) (diagMat (fun i => (sp4SO4Labels i).1)) ∧
    matEq (so4CasimirR2 (so4Subalgebra sp4Rep)) (diagMat (fun i => (sp4SO4Labels i).2)) ∧
    matEq (so4CasimirL (so4Subalgebra so5VecRep)) (diagMat (fun i => (so5VecSO4Labels i).1)) ∧
    matEq (so4CasimirR2 (so4Subalgebra so5VecRep)) (diagMat (fun i => (so5VecSO4Labels i).2)) ∧
    matEq (so4CasimirL (so4Subalgebra so5AdjRep)) (diagMat (fun i => (so5AdjSO4Labels i).1)) ∧
    matEq (so4CasimirR2 (so4Subalgebra so5AdjRep)) (diagMat (fun i => (so5AdjSO4Labels i).2)) ∧
    -- (3) Complete explicit SO(5) Clebsch-Gordan decomposition V(1,0) ⊗ V(1,0) = V(2,0) ⊕ V(0,1) ⊕ V(0,0):
    --     equivariance, mutual orthogonality, Gram norms, completeness, and SO(5):SO(4) isoscalar factorization.
    IsB2Intertwiner so5AdjRep (b2Tensor sp4Rep sp4Rep) (matTrans cgSpinAdj) ∧
    IsB2Intertwiner (b2Tensor sp4Rep sp4Rep) so5AdjRep (matMul (diagMat (fun r => 4 / cgSpinAdjNorm r)) cgSpinAdj) ∧
    IsB2Intertwiner so5VecRep (b2Tensor sp4Rep sp4Rep) (matTrans cgSpinVec) ∧
    IsB2Intertwiner (b2Tensor sp4Rep sp4Rep) so5VecRep (matMul (diagMat (fun r => 4 / cgSpinVecNorm r)) cgSpinVec) ∧
    IsB2Intertwiner (b2Tensor sp4Rep sp4Rep) trivRep cgSpinTriv ∧
    matEq (matMul cgSpinAdj (matTrans cgSpinVec)) (matZero 10 5) ∧
    matEq (matMul cgSpinAdj (matTrans cgSpinTriv)) (matZero 10 1) ∧
    matEq (matMul cgSpinVec (matTrans cgSpinTriv)) (matZero 5 1) ∧
    matEq (matMul cgSpinAdj (matTrans cgSpinAdj)) (diagMat cgSpinAdjNorm) ∧
    matEq (matMul cgSpinVec (matTrans cgSpinVec)) (diagMat cgSpinVecNorm) ∧
    matEq (matMul cgSpinTriv (matTrans cgSpinTriv)) (diagMat (fun _ => 4)) ∧
    matEq
      (matAdd
        (matMul (matTrans cgSpinAdj) (matMul (diagMat (fun r => 4 / cgSpinAdjNorm r)) cgSpinAdj))
        (matAdd
          (matMul (matTrans cgSpinVec) (matMul (diagMat (fun r => 4 / cgSpinVecNorm r)) cgSpinVec))
          (matMul (matTrans cgSpinTriv) cgSpinTriv)))
      (matScale 4 (matId 16)) ∧
    (∀ c : Fin 16,
      cgSpinVec 2 c = 1 * su2SingletR c + (-1) * su2SingletL c ∧
      cgSpinTriv 0 c = 1 * su2SingletR c + 1 * su2SingletL c) ∧
    -- (4) Explicit vector ⊗ vector intertwiners V(2,0) ↪ V(0,1) ⊗ V(0,1) → V(0,0), orthogonality,
    --     and exact Casimir minimal polynomial C(C - 24)(C - 40) = 0 on V(0,1) ⊗ V(0,1) = V(0,2) ⊕ V(2,0) ⊕ V(0,0).
    IsB2Intertwiner so5AdjRep (b2Tensor so5VecRep so5VecRep) cgAdjInVec2 ∧
    IsB2Intertwiner (b2Tensor so5VecRep so5VecRep) trivRep cgVecTriv ∧
    matEq (matMul cgVecTriv cgAdjInVec2) (matZero 1 10) ∧
    matEq (matMul (b2Casimir2 (b2Tensor so5VecRep so5VecRep)) cgAdjInVec2) (matScale 24 cgAdjInVec2) ∧
    -- (5) Non-multiplicity-free obstruction: constructive proof that dim Hom_{so(5)}(V(2,0) ⊗ V(1,1), V(1,1)) >= 2
    --     via two linearly independent equivariant maps outerMultMap1, outerMultMap2 into End(V(1,1)).
    matEq (matMul projV11 projV11) (matScale 20 projV11) ∧
    matTr projV11 = 320 ∧
    IsB2Intertwiner (b2Tensor so5VecRep sp4Rep) (b2Tensor so5VecRep sp4Rep) projV11 ∧
    IsAdjIntertwiner (b2Tensor so5VecRep sp4Rep) outerMultMap1 ∧
    IsAdjIntertwiner (b2Tensor so5VecRep sp4Rep) outerMultMap2 ∧
    (∀ v : Fin 10 → Int,
      matEq (matMul projV11 (outerMultMap1 v)) (matScale 20 (outerMultMap1 v)) ∧
      matEq (matMul (outerMultMap1 v) projV11) (matScale 20 (outerMultMap1 v)) ∧
      matEq (matMul projV11 (outerMultMap2 v)) (matScale 20 (outerMultMap2 v)) ∧
      matEq (matMul (outerMultMap2 v) projV11) (matScale 20 (outerMultMap2 v))) ∧
    (∀ c1 c2 : Int,
      (∀ v : Fin 10 → Int, ∀ i j : Fin 20, c1 * outerMultMap1 v i j + c2 * outerMultMap2 v i j = 0) →
      c1 = 0 ∧ c2 = 0) := by
  sorry

end OMA.S_mo_278224
