import Mathlib

/-!
# Complex 4-dimensional Lie subalgebras of o(4, C) and o(3, C) ⋉ C^3

Source: https://mathoverflow.net/questions/369502

We classify all 4-dimensional complex Lie subalgebras of:
1. The complex orthogonal Lie algebra `o(4, ℂ) = {A ∈ M₄(ℂ) | Aᵀ = -A}`, up to `O(4, ℂ)`-conjugacy:
   there are exactly 3 conjugacy classes, represented by `sl(2, ℂ) × ℂ` (with semisimple or
   nilpotent 1D factor) and `b₂ × b₂` (product of two Borel subalgebras).
2. The complex Euclidean Lie algebra `o(3, ℂ) ⋉ ℂ³`, up to `(O(3, ℂ) ⋉ ℂ³)`-conjugacy:
   there are exactly 3 conjugacy classes, represented by `ℂ·h ⋉ ℂ³` (`h` semisimple),
   `ℂ·n ⋉ ℂ³` (`n` nilpotent), and `b₂ ⋉ ℂ²` (Borel subalgebra acting on its unique
   2-dimensional invariant subspace).
-/

namespace OMA.S_mo_369502

open Matrix

/-- The complex orthogonal Lie algebra `o(n, ℂ)` of `n × n` skew-symmetric complex matrices. -/
structure OMat (n : ℕ) where
  val : Matrix (Fin n) (Fin n) ℂ
  skew : valᵀ = -val

abbrev o (n : ℕ) := OMat n

instance (n : ℕ) : AddCommGroup (OMat n) where
  add A B := ⟨A.val + B.val, by rw [Matrix.transpose_add, A.skew, B.skew, neg_add]⟩
  add_assoc A B C := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact add_assoc _ _ _
  zero := ⟨0, by simp⟩
  zero_add A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact zero_add _
  add_zero A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact add_zero _
  nsmul k A := ⟨k • A.val, by rw [Matrix.transpose_smul, A.skew, smul_neg]⟩
  nsmul_zero A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact zero_nsmul _
  nsmul_succ k A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact succ_nsmul _ _
  neg A := ⟨-A.val, by rw [Matrix.transpose_neg, A.skew]⟩
  zsmul k A := ⟨k • A.val, by rw [Matrix.transpose_smul, A.skew, smul_neg]⟩
  zsmul_zero' A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact zero_zsmul _
  zsmul_succ' k A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    change ((k.succ : ℤ) • A.val) = ((k : ℤ) • A.val) + A.val
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' k A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    change (Int.negSucc k • A.val) = -(((k.succ : ℤ) • A.val))
    rw [Int.negSucc_eq, neg_smul, Nat.cast_succ, add_smul, one_smul]
  neg_add_cancel A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact neg_add_cancel _
  add_comm A B := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact add_comm _ _

instance (n : ℕ) : Module ℂ (OMat n) where
  smul c A := ⟨c • A.val, by rw [Matrix.transpose_smul, A.skew, smul_neg]⟩
  one_smul A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact one_smul _ _
  mul_smul c d A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact mul_smul _ _ _
  smul_zero c := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact smul_zero _
  smul_add c A B := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact smul_add _ _ _
  add_smul c d A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact add_smul _ _ _
  zero_smul A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact zero_smul _ _

instance (n : ℕ) : Bracket (OMat n) (OMat n) where
  bracket A B := ⟨A.val * B.val - B.val * A.val, by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, A.skew, B.skew]
    simp only [neg_mul, mul_neg, neg_neg, neg_sub]⟩

instance (n : ℕ) : LieRing (OMat n) where
  add_lie A B C := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    change (A.val + B.val) * C.val - C.val * (A.val + B.val) =
      (A.val * C.val - C.val * A.val) + (B.val * C.val - C.val * B.val)
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  lie_add A B C := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    change A.val * (B.val + C.val) - (B.val + C.val) * A.val =
      (A.val * B.val - B.val * A.val) + (A.val * C.val - C.val * A.val)
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  lie_self A := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    exact sub_self (A.val * A.val)
  leibniz_lie A B C := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    change A.val * (B.val * C.val - C.val * B.val) - (B.val * C.val - C.val * B.val) * A.val =
      (A.val * B.val - B.val * A.val) * C.val - C.val * (A.val * B.val - B.val * A.val) +
        (B.val * (A.val * C.val - C.val * A.val) - (A.val * C.val - C.val * A.val) * B.val)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel

instance (n : ℕ) : LieAlgebra ℂ (OMat n) where
  lie_smul c A B := by
    apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
    change A.val * (c • B.val) - (c • B.val) * A.val = c • (A.val * B.val - B.val * A.val)
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- The complex Euclidean Lie algebra `o(3, ℂ) ⋉ ℂ³`. -/
structure EucLie where
  toO : o 3
  vec : Fin 3 → ℂ

instance : AddCommGroup EucLie where
  add x y := ⟨x.toO + y.toO, x.vec + y.vec⟩
  add_assoc x y z := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
  zero := ⟨0, 0⟩
  zero_add x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact zero_add _
    · exact zero_add _
  add_zero x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact add_zero _
    · exact add_zero _
  nsmul n x := ⟨n • x.toO, n • x.vec⟩
  nsmul_zero x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact zero_nsmul _
    · exact zero_nsmul _
  nsmul_succ n x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact succ_nsmul _ _
    · exact succ_nsmul _ _
  neg x := ⟨-x.toO, -x.vec⟩
  zsmul n x := ⟨n • x.toO, n • x.vec⟩
  zsmul_zero' x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact zero_zsmul _
    · exact zero_zsmul _
  zsmul_succ' n x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · change ((n.succ : ℤ) • x.toO) = ((n : ℤ) • x.toO) + x.toO
      rw [Nat.cast_succ, add_smul, one_smul]
    · change ((n.succ : ℤ) • x.vec) = ((n : ℤ) • x.vec) + x.vec
      rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · change (Int.negSucc n • x.toO) = -(((n.succ : ℤ) • x.toO))
      rw [Int.negSucc_eq, neg_smul, Nat.cast_succ, add_smul, one_smul]
    · change (Int.negSucc n • x.vec) = -(((n.succ : ℤ) • x.vec))
      rw [Int.negSucc_eq, neg_smul, Nat.cast_succ, add_smul, one_smul]
  neg_add_cancel x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact neg_add_cancel _
    · exact neg_add_cancel _
  add_comm x y := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact add_comm _ _
    · exact add_comm _ _

instance : Module ℂ EucLie where
  smul c x := ⟨c • x.toO, c • x.vec⟩
  one_smul x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact one_smul _ _
    · exact one_smul _ _
  mul_smul c d x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact mul_smul _ _ _
    · exact mul_smul _ _ _
  smul_zero c := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact smul_zero _
    · exact smul_zero _
  smul_add c x y := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact smul_add _ _ _
    · exact smul_add _ _ _
  add_smul c d x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact add_smul _ _ _
    · exact add_smul _ _ _
  zero_smul x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact zero_smul _ _
    · exact zero_smul _ _

instance : Bracket EucLie EucLie where
  bracket x y := ⟨⁅x.toO, y.toO⁆, x.toO.val *ᵥ y.vec - y.toO.val *ᵥ x.vec⟩

instance : LieRing EucLie where
  add_lie x y z := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact add_lie x.toO y.toO z.toO
    · change (x.toO.val + y.toO.val) *ᵥ z.vec - z.toO.val *ᵥ (x.vec + y.vec) =
        (x.toO.val *ᵥ z.vec - z.toO.val *ᵥ x.vec) + (y.toO.val *ᵥ z.vec - z.toO.val *ᵥ y.vec)
      simp only [Matrix.add_mulVec, Matrix.mulVec_add]
      abel
  lie_add x y z := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact lie_add x.toO y.toO z.toO
    · change x.toO.val *ᵥ (y.vec + z.vec) - (y.toO.val + z.toO.val) *ᵥ x.vec =
        (x.toO.val *ᵥ y.vec - y.toO.val *ᵥ x.vec) + (x.toO.val *ᵥ z.vec - z.toO.val *ᵥ x.vec)
      simp only [Matrix.add_mulVec, Matrix.mulVec_add]
      abel
  lie_self x := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact lie_self x.toO
    · change x.toO.val *ᵥ x.vec - x.toO.val *ᵥ x.vec = 0
      exact sub_self _
  leibniz_lie x y z := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact leibniz_lie x.toO y.toO z.toO
    · change x.toO.val *ᵥ (y.toO.val *ᵥ z.vec - z.toO.val *ᵥ y.vec) -
          (y.toO.val * z.toO.val - z.toO.val * y.toO.val) *ᵥ x.vec =
        (x.toO.val * y.toO.val - y.toO.val * x.toO.val) *ᵥ z.vec -
          z.toO.val *ᵥ (x.toO.val *ᵥ y.vec - y.toO.val *ᵥ x.vec) +
          (y.toO.val *ᵥ (x.toO.val *ᵥ z.vec - z.toO.val *ᵥ x.vec) -
            (x.toO.val * z.toO.val - z.toO.val * x.toO.val) *ᵥ y.vec)
      simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      abel

instance : LieAlgebra ℂ EucLie where
  lie_smul c x y := by
    apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
      cases x; cases y; cases h1; cases h2; rfl)
    · exact lie_smul c x.toO y.toO
    · change x.toO.val *ᵥ (c • y.vec) - (c • y.toO.val) *ᵥ x.vec =
        c • (x.toO.val *ᵥ y.vec - y.toO.val *ᵥ x.vec)
      simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_sub]

/-- Conjugation automorphism of `o(n, ℂ)` by `P ∈ O(n, ℂ)` (`Pᵀ * P = 1`). -/
noncomputable def conjO {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : Pᵀ * P = 1) :
    o n ≃ₗ⁅ℂ⁆ o n :=
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  { toFun := fun A =>
      ⟨P * A.val * Pᵀ, by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, A.skew]
        simp [mul_assoc]⟩
    invFun := fun A =>
      ⟨Pᵀ * A.val * P, by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, A.skew]
        simp [mul_assoc]⟩
    left_inv := fun A => by
      apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
      calc
        Pᵀ * (P * A.val * Pᵀ) * P = (Pᵀ * P) * A.val * (Pᵀ * P) := by simp [mul_assoc]
        _ = A.val := by rw [hP, one_mul, mul_one]
    right_inv := fun A => by
      apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
      calc
        P * (Pᵀ * A.val * P) * Pᵀ = (P * Pᵀ) * A.val * (P * Pᵀ) := by simp [mul_assoc]
        _ = A.val := by rw [hP', one_mul, mul_one]
    map_add' := fun A B => by
      apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
      change P * (A.val + B.val) * Pᵀ = P * A.val * Pᵀ + P * B.val * Pᵀ
      simp only [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c A => by
      apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
      change P * (c • A.val) * Pᵀ = c • (P * A.val * Pᵀ)
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    map_lie' := fun {A B} => by
      apply (show ∀ {x y : OMat n}, x.val = y.val → x = y from fun {x y} h => by cases x; cases y; cases h; rfl)
      change P * (A.val * B.val - B.val * A.val) * Pᵀ =
        (P * A.val * Pᵀ) * (P * B.val * Pᵀ) - (P * B.val * Pᵀ) * (P * A.val * Pᵀ)
      calc
        P * (A.val * B.val - B.val * A.val) * Pᵀ
            = P * A.val * (Pᵀ * P) * B.val * Pᵀ - P * B.val * (Pᵀ * P) * A.val * Pᵀ := by
              rw [hP]; simp [mul_sub, sub_mul, mul_assoc]
        _ = (P * A.val * Pᵀ) * (P * B.val * Pᵀ) - (P * B.val * Pᵀ) * (P * A.val * Pᵀ) := by
              simp only [mul_assoc] }

/-- Conjugation automorphism of `o(3, ℂ) ⋉ ℂ³` by `(P, c) ∈ O(3, ℂ) ⋉ ℂ³`. -/
noncomputable def conjEuc (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (c : Fin 3 → ℂ) :
    EucLie ≃ₗ⁅ℂ⁆ EucLie :=
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  { toFun := fun x =>
      let A' := conjO P hP x.toO
      ⟨A', P *ᵥ x.vec - A'.val *ᵥ c⟩
    invFun := fun y =>
      let A := (conjO P hP).symm y.toO
      ⟨A, Pᵀ *ᵥ (y.vec + y.toO.val *ᵥ c)⟩
    left_inv := fun x => by
      apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
        cases x; cases y; cases h1; cases h2; rfl)
      · exact (conjO P hP).symm_apply_apply x.toO
      · change Pᵀ *ᵥ ((P *ᵥ x.vec - (P * x.toO.val * Pᵀ) *ᵥ c) +
            (P * x.toO.val * Pᵀ) *ᵥ c) = x.vec
        rw [sub_add_cancel, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
    right_inv := fun y => by
      apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
        cases x; cases y; cases h1; cases h2; rfl)
      · exact (conjO P hP).apply_symm_apply y.toO
      · change P *ᵥ (Pᵀ *ᵥ (y.vec + y.toO.val *ᵥ c)) -
            (P * (Pᵀ * y.toO.val * P) * Pᵀ) *ᵥ c = y.vec
        have hA : P * (Pᵀ * y.toO.val * P) * Pᵀ = y.toO.val := by
          calc
            P * (Pᵀ * y.toO.val * P) * Pᵀ = (P * Pᵀ) * y.toO.val * (P * Pᵀ) := by
              simp [mul_assoc]
            _ = y.toO.val := by rw [hP', one_mul, mul_one]
        rw [Matrix.mulVec_mulVec, hP', Matrix.one_mulVec, hA, add_sub_cancel_right]
    map_add' := fun x y => by
      apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
        cases x; cases y; cases h1; cases h2; rfl)
      · exact (conjO P hP).map_add x.toO y.toO
      · change P *ᵥ (x.vec + y.vec) - (P * (x.toO.val + y.toO.val) * Pᵀ) *ᵥ c =
          (P *ᵥ x.vec - (P * x.toO.val * Pᵀ) *ᵥ c) + (P *ᵥ y.vec - (P * y.toO.val * Pᵀ) *ᵥ c)
        simp only [Matrix.mulVec_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
        funext i
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
    map_smul' := fun r x => by
      apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
        cases x; cases y; cases h1; cases h2; rfl)
      · exact (conjO P hP).map_smul r x.toO
      · change P *ᵥ (r • x.vec) - (P * (r • x.toO.val) * Pᵀ) *ᵥ c =
          r • (P *ᵥ x.vec - (P * x.toO.val * Pᵀ) *ᵥ c)
        simp only [Matrix.mulVec_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec,
          smul_sub]
    map_lie' := fun {x y} => by
      apply (show ∀ {x y : EucLie}, x.toO = y.toO → x.vec = y.vec → x = y from fun {x y} h1 h2 => by
        cases x; cases y; cases h1; cases h2; rfl)
      · exact (conjO P hP).map_lie x.toO y.toO
      · change P *ᵥ (x.toO.val *ᵥ y.vec - y.toO.val *ᵥ x.vec) -
            (P * (x.toO.val * y.toO.val - y.toO.val * x.toO.val) * Pᵀ) *ᵥ c =
          (P * x.toO.val * Pᵀ) *ᵥ (P *ᵥ y.vec - (P * y.toO.val * Pᵀ) *ᵥ c) -
            (P * y.toO.val * Pᵀ) *ᵥ (P *ᵥ x.vec - (P * x.toO.val * Pᵀ) *ᵥ c)
        have h1 : (P * x.toO.val * Pᵀ) *ᵥ (P *ᵥ y.vec) = P *ᵥ (x.toO.val *ᵥ y.vec) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (P * x.toO.val) Pᵀ P, hP, Matrix.mul_one,
            ← Matrix.mulVec_mulVec]
        have h2 : (P * y.toO.val * Pᵀ) *ᵥ (P *ᵥ x.vec) = P *ᵥ (y.toO.val *ᵥ x.vec) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (P * y.toO.val) Pᵀ P, hP, Matrix.mul_one,
            ← Matrix.mulVec_mulVec]
        have h3 : (P * (x.toO.val * y.toO.val - y.toO.val * x.toO.val) * Pᵀ) *ᵥ c =
            (P * x.toO.val * Pᵀ) *ᵥ ((P * y.toO.val * Pᵀ) *ᵥ c) -
              (P * y.toO.val * Pᵀ) *ᵥ ((P * x.toO.val * Pᵀ) *ᵥ c) := by
          have hm : P * (x.toO.val * y.toO.val - y.toO.val * x.toO.val) * Pᵀ =
              (P * x.toO.val * Pᵀ) * (P * y.toO.val * Pᵀ) -
                (P * y.toO.val * Pᵀ) * (P * x.toO.val * Pᵀ) := by
            calc
              P * (x.toO.val * y.toO.val - y.toO.val * x.toO.val) * Pᵀ
                  = P * x.toO.val * (Pᵀ * P) * y.toO.val * Pᵀ -
                      P * y.toO.val * (Pᵀ * P) * x.toO.val * Pᵀ := by
                    rw [hP]; simp [mul_sub, sub_mul, mul_assoc]
              _ = _ := by simp only [mul_assoc]
          rw [hm, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub, h1, h2, h3]
        funext i
        simp only [Pi.sub_apply]
        ring }

/-- Standard isomorphism `(u, v) ↦ (1/2) (L(0, u) - R(0, v))` from `ℂ³ × ℂ³` into `o(4, ℂ)`. -/
noncomputable def phi4Mat (u v : Fin 3 → ℂ) : o 4 :=
  ⟨Matrix.of fun i j => (1 / 2 : ℂ) * match i, j with
    | 0, 1 => -(u 0 - v 0) | 0, 2 => -(u 1 - v 1) | 0, 3 => -(u 2 - v 2)
    | 1, 0 => u 0 - v 0    | 1, 2 => -(u 2 + v 2) | 1, 3 => u 1 + v 1
    | 2, 0 => u 1 - v 1    | 2, 1 => u 2 + v 2    | 2, 3 => -(u 0 + v 0)
    | 3, 0 => u 2 - v 2    | 3, 1 => -(u 1 + v 1) | 3, 2 => u 0 + v 0
    | _, _ => 0, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring⟩

/-- Cross-product embedding `ℂ³ → o(3, ℂ)`. -/
def hatMat (u : Fin 3 → ℂ) : o 3 :=
  ⟨Matrix.of fun i j => match i, j with
    | 0, 1 => -u 2 | 0, 2 => u 1
    | 1, 0 => u 2  | 1, 2 => -u 0
    | 2, 0 => -u 1 | 2, 1 => u 0
    | _, _ => 0, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

private def b1 : Fin 3 → ℂ := ![1, 0, 0]
private def b2 : Fin 3 → ℂ := ![0, 1, 0]
private def b3 : Fin 3 → ℂ := ![0, 0, 1]
private def hVec : Fin 3 → ℂ := ![-Complex.I, 0, 0]
private def nVec : Fin 3 → ℂ := ![0, 1, Complex.I]

/-- The 3 canonical `O(4, ℂ)`-conjugacy representatives of 4-dimensional Lie subalgebras of `o(4, ℂ)`. -/
noncomputable def canonO4 : Fin 3 → LieSubalgebra ℂ (o 4)
  | 0 => LieSubalgebra.lieSpan ℂ (o 4) {phi4Mat b1 0, phi4Mat b2 0, phi4Mat b3 0, phi4Mat 0 b1}
  | 1 => LieSubalgebra.lieSpan ℂ (o 4) {phi4Mat b1 0, phi4Mat b2 0, phi4Mat b3 0, phi4Mat 0 nVec}
  | 2 => LieSubalgebra.lieSpan ℂ (o 4) {phi4Mat hVec 0, phi4Mat nVec 0, phi4Mat 0 hVec, phi4Mat 0 nVec}

/-- The 3 canonical `(O(3, ℂ) ⋉ ℂ³)`-conjugacy representatives of 4-dimensional Lie subalgebras
of `o(3, ℂ) ⋉ ℂ³`. -/
noncomputable def canonEuc : Fin 3 → LieSubalgebra ℂ EucLie
  | 0 => LieSubalgebra.lieSpan ℂ EucLie {⟨hatMat b1, 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩}
  | 1 => LieSubalgebra.lieSpan ℂ EucLie {⟨hatMat nVec, 0⟩, ⟨0, b1⟩, ⟨0, b2⟩, ⟨0, b3⟩}
  | 2 => LieSubalgebra.lieSpan ℂ EucLie {⟨hatMat hVec, 0⟩, ⟨hatMat nVec, 0⟩, ⟨0, hVec⟩, ⟨0, nVec⟩}

/-- Complete classification of all complex 4-dimensional Lie subalgebras of `o(4, ℂ)` (up to
`O(4, ℂ)`-conjugacy) and of `o(3, ℂ) ⋉ ℂ³` (up to `(O(3, ℂ) ⋉ ℂ³)`-conjugacy). -/
theorem main :
    (∀ i : Fin 3, Module.finrank ℂ (canonO4 i) = 4) ∧
    (∀ H : LieSubalgebra ℂ (o 4),
      Module.finrank ℂ H = 4 ↔
        ∃! i : Fin 3, ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (hP : Pᵀ * P = 1),
          H = (canonO4 i).map (conjO P hP).toLieHom) ∧
    (∀ i : Fin 3, Module.finrank ℂ (canonEuc i) = 4) ∧
    (∀ H : LieSubalgebra ℂ EucLie,
      Module.finrank ℂ H = 4 ↔
        ∃! i : Fin 3, ∃ (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (c : Fin 3 → ℂ),
          H = (canonEuc i).map (conjEuc P hP c).toLieHom) := by
  sorry

end OMA.S_mo_369502
