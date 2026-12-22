import OMAStatements.S_mo_369502

open OMA.S_mo_369502
open Matrix

namespace OMA.P_mo_369502

-- ============================================================================
-- Section 1: Basic extensionality and C^3 cross / dot product toolkit
-- ============================================================================

lemma omat_ext {n : ℕ} {A B : o n} (h : A.val = B.val) : A = B := by
  cases A; cases B; cases h; rfl

lemma euclie_ext {x y : EucLie} (h1 : x.toO = y.toO) (h2 : x.vec = y.vec) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

@[simp] lemma omat_add_val {n : ℕ} (A B : o n) : (A + B).val = A.val + B.val := rfl
@[simp] lemma omat_neg_val {n : ℕ} (A : o n) : (-A).val = -A.val := rfl
@[simp] lemma omat_sub_val {n : ℕ} (A B : o n) : (A - B).val = A.val - B.val := by
  rw [sub_eq_add_neg, omat_add_val, omat_neg_val, sub_eq_add_neg]
@[simp] lemma omat_zero_val {n : ℕ} : (0 : o n).val = 0 := rfl
@[simp] lemma omat_smul_val {n : ℕ} (c : ℂ) (A : o n) : (c • A).val = c • A.val := rfl
@[simp] lemma omat_lie_val {n : ℕ} (A B : o n) : ⁅A, B⁆.val = A.val * B.val - B.val * A.val := rfl
@[simp] lemma conjO_val {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : Pᵀ * P = 1) (A : o n) :
    (conjO P hP A).val = P * A.val * Pᵀ := rfl

@[simp] lemma euclie_add_toO (x y : EucLie) : (x + y).toO = x.toO + y.toO := rfl
@[simp] lemma euclie_add_vec (x y : EucLie) : (x + y).vec = x.vec + y.vec := rfl
@[simp] lemma euclie_neg_toO (x : EucLie) : (-x).toO = -x.toO := rfl
@[simp] lemma euclie_neg_vec (x : EucLie) : (-x).vec = -x.vec := rfl
@[simp] lemma euclie_sub_toO (x y : EucLie) : (x - y).toO = x.toO - y.toO := by
  rw [sub_eq_add_neg, euclie_add_toO, euclie_neg_toO, sub_eq_add_neg]
@[simp] lemma euclie_sub_vec (x y : EucLie) : (x - y).vec = x.vec - y.vec := by
  rw [sub_eq_add_neg, euclie_add_vec, euclie_neg_vec, sub_eq_add_neg]
@[simp] lemma euclie_zero_toO : (0 : EucLie).toO = 0 := rfl
@[simp] lemma euclie_zero_vec : (0 : EucLie).vec = 0 := rfl
@[simp] lemma euclie_smul_toO (c : ℂ) (x : EucLie) : (c • x).toO = c • x.toO := rfl
@[simp] lemma euclie_smul_vec (c : ℂ) (x : EucLie) : (c • x).vec = c • x.vec := rfl
@[simp] lemma euclie_lie_toO (x y : EucLie) : ⁅x, y⁆.toO = ⁅x.toO, y.toO⁆ := rfl
@[simp] lemma euclie_lie_vec (x y : EucLie) :
    ⁅x, y⁆.vec = x.toO.val *ᵥ y.vec - y.toO.val *ᵥ x.vec := rfl
@[simp] lemma conjEuc_toO (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (c : Fin 3 → ℂ)
    (x : EucLie) : (conjEuc P hP c x).toO = conjO P hP x.toO := rfl
@[simp] lemma conjEuc_vec (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (c : Fin 3 → ℂ)
    (x : EucLie) : (conjEuc P hP c x).vec = P *ᵥ x.vec - (conjO P hP x.toO).val *ᵥ c := rfl

def e1 : Fin 3 → ℂ := ![1, 0, 0]
def e2 : Fin 3 → ℂ := ![0, 1, 0]
def e3 : Fin 3 → ℂ := ![0, 0, 1]
def hv : Fin 3 → ℂ := ![-Complex.I, 0, 0]
def nv : Fin 3 → ℂ := ![0, 1, Complex.I]

def dot3 (u v : Fin 3 → ℂ) : ℂ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def cross (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma dot3_comm (u v : Fin 3 → ℂ) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

lemma dot3_add_left (u v w : Fin 3 → ℂ) : dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp only [dot3, Pi.add_apply]; ring

lemma dot3_add_right (u v w : Fin 3 → ℂ) : dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp only [dot3, Pi.add_apply]; ring

lemma dot3_smul_left (c : ℂ) (u v : Fin 3 → ℂ) : dot3 (c • u) v = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

lemma dot3_smul_right (c : ℂ) (u v : Fin 3 → ℂ) : dot3 u (c • v) = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

lemma cross_self (u : Fin 3 → ℂ) : cross u u = 0 := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_zero_left (u : Fin 3 → ℂ) : cross 0 u = 0 := by
  ext i; fin_cases i <;> simp [cross]

lemma cross_zero_right (u : Fin 3 → ℂ) : cross u 0 = 0 := by
  ext i; fin_cases i <;> simp [cross]

lemma cross_anticomm (u v : Fin 3 → ℂ) : cross u v = -cross v u := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_add_left (u v w : Fin 3 → ℂ) : cross (u + v) w = cross u w + cross v w := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_add_right (u v w : Fin 3 → ℂ) : cross u (v + w) = cross u v + cross u w := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_smul_left (c : ℂ) (u v : Fin 3 → ℂ) : cross (c • u) v = c • cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma cross_smul_right (c : ℂ) (u v : Fin 3 → ℂ) : cross u (c • v) = c • cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma dot3_cross_left (u v : Fin 3 → ℂ) : dot3 (cross u v) u = 0 := by
  simp only [dot3, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma dot3_cross_right (u v : Fin 3 → ℂ) : dot3 (cross u v) v = 0 := by
  simp only [dot3, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma cross_cross (u v w : Fin 3 → ℂ) :
    cross u (cross v w) = dot3 u w • v - dot3 u v • w := by
  ext i; fin_cases i <;> simp [cross, dot3] <;> ring

lemma cross_hv_nv : cross hv nv = -nv := by
  ext i; fin_cases i <;> simp [cross, hv, nv]

lemma cross_nv_hv : cross nv hv = nv := by
  rw [cross_anticomm, cross_hv_nv, neg_neg]

lemma cross_e1_e2 : cross e1 e2 = e3 := by
  ext i; fin_cases i <;> simp [cross, e1, e2, e3]

lemma cross_e2_e3 : cross e2 e3 = e1 := by
  ext i; fin_cases i <;> simp [cross, e1, e2, e3]

lemma cross_e3_e1 : cross e3 e1 = e2 := by
  ext i; fin_cases i <;> simp [cross, e1, e2, e3]

def unhat (A : o 3) : Fin 3 → ℂ := ![A.val 2 1, A.val 0 2, A.val 1 0]

lemma hatMat_add (u v : Fin 3 → ℂ) : hatMat (u + v) = hatMat u + hatMat v := by
  apply omat_ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hatMat] <;> ring

lemma hatMat_smul (c : ℂ) (u : Fin 3 → ℂ) : hatMat (c • u) = c • hatMat u := by
  apply omat_ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hatMat]

lemma hatMat_zero : hatMat 0 = 0 := by
  apply omat_ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hatMat]

lemma hatMat_unhat (A : o 3) : hatMat (unhat A) = A := by
  have hsk : ∀ i j, A.val j i = -A.val i j := fun i j => by
    have := congr_fun (congr_fun A.skew i) j
    simpa [Matrix.transpose_apply] using this
  have hdiag : ∀ i, A.val i i = 0 := fun i => by
    have := hsk i i
    linear_combination (1 / 2 : ℂ) * this
  apply omat_ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMat, unhat, hdiag, hsk 1 0, hsk 2 1, hsk 0 2]

lemma unhat_hatMat (u : Fin 3 → ℂ) : unhat (hatMat u) = u := by
  ext i; fin_cases i <;> simp [hatMat, unhat]

def hatEquiv : (Fin 3 → ℂ) ≃ₗ[ℂ] o 3 where
  toFun := hatMat
  invFun := unhat
  left_inv := unhat_hatMat
  right_inv := hatMat_unhat
  map_add' := hatMat_add
  map_smul' := hatMat_smul

instance : FiniteDimensional ℂ (o 3) := LinearEquiv.finiteDimensional hatEquiv

lemma hatMat_mulVec (u v : Fin 3 → ℂ) : (hatMat u).val *ᵥ v = cross u v := by
  ext i; fin_cases i <;> simp [hatMat, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma hatMat_lie (u v : Fin 3 → ℂ) : ⁅hatMat u, hatMat v⁆ = hatMat (cross u v) := by
  apply omat_ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hatMat, cross, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma trace_hatMat_sq (u : Fin 3 → ℂ) :
    Matrix.trace ((hatMat u).val * (hatMat u).val) = -2 * dot3 u u := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, hatMat, dot3]
  ring

def phi4Inv (A : o 4) : (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  (![A.val 3 2 + A.val 1 0, A.val 1 3 + A.val 2 0, A.val 2 1 + A.val 3 0],
   ![A.val 3 2 - A.val 1 0, A.val 1 3 - A.val 2 0, A.val 2 1 - A.val 3 0])

lemma phi4Mat_add (u₁ v₁ u₂ v₂ : Fin 3 → ℂ) :
    phi4Mat (u₁ + u₂) (v₁ + v₂) = phi4Mat u₁ v₁ + phi4Mat u₂ v₂ := by
  apply omat_ext; ext i j; fin_cases i <;> fin_cases j <;> simp [phi4Mat] <;> ring

lemma phi4Mat_smul (c : ℂ) (u v : Fin 3 → ℂ) :
    phi4Mat (c • u) (c • v) = c • phi4Mat u v := by
  apply omat_ext; ext i j; fin_cases i <;> fin_cases j <;> simp [phi4Mat] <;> ring

lemma phi4Mat_zero : phi4Mat 0 0 = 0 := by
  apply omat_ext; ext i j; fin_cases i <;> fin_cases j <;> simp [phi4Mat]

lemma phi4Inv_phi4Mat (u v : Fin 3 → ℂ) : phi4Inv (phi4Mat u v) = (u, v) := by
  ext i <;> (fin_cases i <;> simp [phi4Inv, phi4Mat] <;> ring)

lemma phi4Mat_phi4Inv (A : o 4) : phi4Mat (phi4Inv A).1 (phi4Inv A).2 = A := by
  have hsk : ∀ i j, A.val j i = -A.val i j := fun i j => by
    have := congr_fun (congr_fun A.skew i) j
    simpa [Matrix.transpose_apply] using this
  have hdiag : ∀ i, A.val i i = 0 := fun i => by
    have := hsk i i
    linear_combination (1 / 2 : ℂ) * this
  apply omat_ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phi4Inv, phi4Mat, hdiag, hsk 1 0, hsk 2 0, hsk 3 0, hsk 2 1, hsk 3 2, hsk 1 3] <;> ring

noncomputable def phi4Equiv : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) ≃ₗ[ℂ] o 4 where
  toFun p := phi4Mat p.1 p.2
  invFun := phi4Inv
  left_inv p := phi4Inv_phi4Mat p.1 p.2
  right_inv := phi4Mat_phi4Inv
  map_add' p q := phi4Mat_add p.1 p.2 q.1 q.2
  map_smul' c p := phi4Mat_smul c p.1 p.2

instance : FiniteDimensional ℂ (o 4) := LinearEquiv.finiteDimensional phi4Equiv

set_option maxHeartbeats 400000 in
lemma phi4Mat_lie (u₁ v₁ u₂ v₂ : Fin 3 → ℂ) :
    ⁅phi4Mat u₁ v₁, phi4Mat u₂ v₂⁆ = phi4Mat (cross u₁ u₂) (cross v₁ v₂) := by
  apply omat_ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phi4Mat, cross, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma phi4Mat_val (u v : Fin 3 → ℂ) : (phi4Mat u v).val =
    !![0, -(u 0 - v 0) / 2, -(u 1 - v 1) / 2, -(u 2 - v 2) / 2;
       (u 0 - v 0) / 2, 0, -(u 2 + v 2) / 2, (u 1 + v 1) / 2;
       (u 1 - v 1) / 2, (u 2 + v 2) / 2, 0, -(u 0 + v 0) / 2;
       (u 2 - v 2) / 2, -(u 1 + v 1) / 2, (u 0 + v 0) / 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phi4Mat] <;> ring

lemma hatMat_val (u : Fin 3 → ℂ) : (hatMat u).val =
    !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hatMat]

lemma phi4Equiv_symm_phi4Mat (u v : Fin 3 → ℂ) : phi4Equiv.symm (phi4Mat u v) = (u, v) :=
  phi4Inv_phi4Mat u v

def eucEquiv : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) ≃ₗ[ℂ] EucLie where
  toFun p := ⟨hatMat p.1, p.2⟩
  invFun x := (unhat x.toO, x.vec)
  left_inv p := by ext <;> simp [unhat_hatMat]
  right_inv x := by apply euclie_ext <;> simp [hatMat_unhat]
  map_add' p q := by apply euclie_ext <;> simp [hatMat_add]
  map_smul' c p := by apply euclie_ext <;> simp [hatMat_smul]

instance : FiniteDimensional ℂ EucLie := LinearEquiv.finiteDimensional eucEquiv

-- ============================================================================
-- Section 2: Complex unit quaternions, O(3, C) and O(4, C) actions
-- ============================================================================

def qL (a b c d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a, -b, -c, -d;
     b,  a, -d,  c;
     c,  d,  a, -b;
     d, -c,  b,  a]

def qR (a b c d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a, -b, -c, -d;
     b,  a,  d, -c;
     c, -d,  a,  b;
     d,  c, -b,  a]

def qAd (a b c d : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c - a * d), 2 * (b * d + a * c);
     2 * (b * c + a * d), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, 2 * (c * d - a * b);
     2 * (b * d - a * c), 2 * (c * d + a * b), a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2]

lemma qAd_mulVec (a b c d : ℂ) (u : Fin 3 → ℂ) : qAd a b c d *ᵥ u =
    ![(a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * u 0 + 2 * (b * c - a * d) * u 1 + 2 * (b * d + a * c) * u 2,
      2 * (b * c + a * d) * u 0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * u 1 + 2 * (c * d - a * b) * u 2,
      2 * (b * d - a * c) * u 0 + 2 * (c * d + a * b) * u 1 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * u 2] := by
  ext i; fin_cases i <;> simp [qAd, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma qL_orth {a b c d : ℂ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (qL a b c d)ᵀ * qL a b c d = 1 := by
  have h1 : (qL a b c d)ᵀ * qL a b c d =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> ring
  rw [h1, h, one_smul]

lemma qR_orth {a b c d : ℂ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (qR a b c d)ᵀ * qR a b c d = 1 := by
  have h1 : (qR a b c d)ᵀ * qR a b c d =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qR, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> ring
  rw [h1, h, one_smul]

lemma qAd_orth {a b c d : ℂ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (qAd a b c d)ᵀ * qAd a b c d = 1 := by
  have h1 : (qAd a b c d)ᵀ * qAd a b c d =
      ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qAd, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring
  rw [h1, h, one_pow, one_smul]

lemma qAd_mul_qAd (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    qAd a₁ b₁ c₁ d₁ * qAd a₂ b₂ c₂ d₂ =
      qAd (a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂)
          (a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂)
          (a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂)
          (a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qAd, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma qMul_norm {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (h1 : a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2 + d₁ ^ 2 = 1)
    (h2 : a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2 + d₂ ^ 2 = 1) :
    (a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂) ^ 2 +
    (a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂) ^ 2 +
    (a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂) ^ 2 +
    (a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂) ^ 2 = 1 := by
  linear_combination (a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2 + d₂ ^ 2) * h1 + h2

set_option maxHeartbeats 1600000 in
lemma conjO_qL {a b c d : ℂ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (u v : Fin 3 → ℂ) :
    conjO (qL a b c d) (qL_orth h) (phi4Mat u v) = phi4Mat (qAd a b c d *ᵥ u) v := by
  have h1 : qL a b c d * (phi4Mat u 0).val * (qL a b c d)ᵀ = (phi4Mat (qAd a b c d *ᵥ u) 0).val := by
    rw [qAd_mulVec, phi4Mat_val, phi4Mat_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qL, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hcomm : qL a b c d * (phi4Mat 0 v).val = (phi4Mat 0 v).val * qL a b c d := by
    rw [phi4Mat_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qL, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have h2 : qL a b c d * (phi4Mat 0 v).val * (qL a b c d)ᵀ = (phi4Mat 0 v).val := by
    rw [hcomm, Matrix.mul_assoc, mul_eq_one_comm.mp (qL_orth h), Matrix.mul_one]
  have hsplit : phi4Mat u v = phi4Mat u 0 + phi4Mat 0 v := by
    rw [← phi4Mat_add, add_zero, zero_add]
  have hsplit2 : phi4Mat (qAd a b c d *ᵥ u) v = phi4Mat (qAd a b c d *ᵥ u) 0 + phi4Mat 0 v := by
    rw [← phi4Mat_add, add_zero, zero_add]
  rw [hsplit, hsplit2, map_add]
  apply omat_ext
  simp only [omat_add_val, conjO_val, h1, h2]

set_option maxHeartbeats 1600000 in
lemma conjO_qR_conj {a b c d : ℂ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (u v : Fin 3 → ℂ) :
    conjO (qR a (-b) (-c) (-d)) (qR_orth (by linear_combination h)) (phi4Mat u v) =
      phi4Mat u (qAd a b c d *ᵥ v) := by
  have hq' : a ^ 2 + (-b) ^ 2 + (-c) ^ 2 + (-d) ^ 2 = 1 := by linear_combination h
  have hcomm : qR a (-b) (-c) (-d) * (phi4Mat u 0).val = (phi4Mat u 0).val * qR a (-b) (-c) (-d) := by
    rw [phi4Mat_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qR, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have h1 : qR a (-b) (-c) (-d) * (phi4Mat u 0).val * (qR a (-b) (-c) (-d))ᵀ = (phi4Mat u 0).val := by
    rw [hcomm, Matrix.mul_assoc, mul_eq_one_comm.mp (qR_orth hq'), Matrix.mul_one]
  have h2 : qR a (-b) (-c) (-d) * (phi4Mat 0 v).val * (qR a (-b) (-c) (-d))ᵀ =
      (phi4Mat 0 (qAd a b c d *ᵥ v)).val := by
    rw [qAd_mulVec, phi4Mat_val, phi4Mat_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qR, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hsplit : phi4Mat u v = phi4Mat u 0 + phi4Mat 0 v := by
    rw [← phi4Mat_add, add_zero, zero_add]
  have hsplit2 : phi4Mat u (qAd a b c d *ᵥ v) = phi4Mat u 0 + phi4Mat 0 (qAd a b c d *ᵥ v) := by
    rw [← phi4Mat_add, add_zero, zero_add]
  rw [hsplit, hsplit2, map_add]
  apply omat_ext
  simp only [omat_add_val, conjO_val, h1, h2]

set_option maxHeartbeats 1600000 in
lemma conjO_qAd {a b c d : ℂ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (u : Fin 3 → ℂ) :
    conjO (qAd a b c d) (qAd_orth h) (hatMat u) = hatMat (qAd a b c d *ᵥ u) := by
  have h1 : qAd a b c d * (hatMat u).val * (qAd a b c d)ᵀ =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (hatMat (qAd a b c d *ᵥ u)).val := by
    rw [qAd_mulVec, hatMat_val, hatMat_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qAd, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  apply omat_ext
  rw [conjO_val, h1, h, one_smul]

lemma orth_dot3 {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : Pᵀ * P = 1) (u v : Fin 3 → ℂ) :
    dot3 (P *ᵥ u) (P *ᵥ v) = dot3 u v := by
  have hd : ∀ x y : Fin 3 → ℂ, dot3 x y = dotProduct x y := fun x y => by
    simp [dot3, dotProduct, Fin.sum_univ_three]
  rw [hd, hd, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hP,
    Matrix.one_mulVec]

lemma qAd_cross {a b c d : ℂ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (u v : Fin 3 → ℂ) :
    cross (qAd a b c d *ᵥ u) (qAd a b c d *ᵥ v) = qAd a b c d *ᵥ cross u v := by
  have h1 := conjO_qAd h (cross u v)
  rw [← hatMat_lie, (conjO (qAd a b c d) (qAd_orth h)).map_lie, conjO_qAd h, conjO_qAd h,
    hatMat_lie] at h1
  have h2 := congrArg unhat h1
  rw [unhat_hatMat, unhat_hatMat] at h2
  exact h2

lemma orth_mul {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ} (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) :
    (P * Q)ᵀ * (P * Q) = 1 := by
  calc
    (P * Q)ᵀ * (P * Q) = Qᵀ * (Pᵀ * P) * Q := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hP, Matrix.mul_one, hQ]

lemma conjO_mul {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ} (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    (A : o n) :
    conjO (P * Q) (orth_mul hP hQ) A = conjO P hP (conjO Q hQ A) := by
  apply omat_ext
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

lemma conjEuc_mul {P Q : Matrix (Fin 3) (Fin 3) ℂ} (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    (c d : Fin 3 → ℂ) (x : EucLie) :
    conjEuc (P * Q) (orth_mul hP hQ) (c + P *ᵥ d) x = conjEuc P hP c (conjEuc Q hQ d x) := by
  apply euclie_ext
  · exact conjO_mul hP hQ x.toO
  · show (P * Q) *ᵥ x.vec - ((P * Q) * x.toO.val * (P * Q)ᵀ) *ᵥ (c + P *ᵥ d) =
      P *ᵥ (Q *ᵥ x.vec - (Q * x.toO.val * Qᵀ) *ᵥ d) - (P * (Q * x.toO.val * Qᵀ) * Pᵀ) *ᵥ c
    have h1 : P * Q * x.toO.val * (Qᵀ * Pᵀ) * P = P * Q * x.toO.val * Qᵀ := by
      calc
        P * Q * x.toO.val * (Qᵀ * Pᵀ) * P = P * Q * x.toO.val * Qᵀ * (Pᵀ * P) := by
          simp only [Matrix.mul_assoc]
        _ = P * Q * x.toO.val * Qᵀ := by rw [hP, Matrix.mul_one]
    have h3 : P * (Q * x.toO.val * Qᵀ) = P * Q * x.toO.val * Qᵀ := by
      simp only [Matrix.mul_assoc]
    have h4 : P * Q * x.toO.val * Qᵀ * Pᵀ = P * Q * x.toO.val * (Qᵀ * Pᵀ) := by
      simp only [Matrix.mul_assoc]
    simp only [Matrix.transpose_mul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [h1, h3, h4]
    abel

lemma conjO_symm_eq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : Pᵀ * P = 1) :
    (conjO P hP).symm = conjO Pᵀ (by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hP) := by
  ext A; rfl

lemma conjEuc_symm_eq {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : Pᵀ * P = 1) (c : Fin 3 → ℂ) :
    (conjEuc P hP c).symm =
      conjEuc Pᵀ (by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hP) (-(Pᵀ *ᵥ c)) := by
  ext x
  apply euclie_ext
  · show (conjO P hP).symm x.toO = conjO Pᵀ _ x.toO
    rw [conjO_symm_eq hP]
  · show Pᵀ *ᵥ (x.vec + x.toO.val *ᵥ c) =
      Pᵀ *ᵥ x.vec - (Pᵀ * x.toO.val * Pᵀᵀ) *ᵥ (-(Pᵀ *ᵥ c))
    have h1 : (Pᵀ * x.toO.val * P) *ᵥ (Pᵀ *ᵥ c) = Pᵀ *ᵥ (x.toO.val *ᵥ c) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Pᵀ * x.toO.val) P Pᵀ,
        mul_eq_one_comm.mp hP, Matrix.mul_one]
    rw [Matrix.transpose_transpose, Matrix.mulVec_neg, sub_neg_eq_add, h1, Matrix.mulVec_add]

def swapMat : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![-1, 1, 1, 1]

lemma swapMat_orth : swapMatᵀ * swapMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

lemma conjO_swap (u v : Fin 3 → ℂ) :
    conjO swapMat swapMat_orth (phi4Mat u v) = phi4Mat v u := by
  apply omat_ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, phi4Mat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

-- ============================================================================
-- Section 3: Transitivity of qAd on unit vectors, isotropic lines, Borels
-- ============================================================================

lemma exists_sqrt (z : ℂ) : ∃ w : ℂ, w ^ 2 = z :=
  IsAlgClosed.exists_pow_nat_eq z zero_lt_two

lemma qAd_mulVec_e1 (a b c d : ℂ) : qAd a b c d *ᵥ e1 =
    ![a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c + a * d), 2 * (b * d - a * c)] := by
  ext i; fin_cases i <;> simp [qAd, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma exists_qAd_e1 (u : Fin 3 → ℂ) (hu : dot3 u u = 1) :
    ∃ a b c d : ℂ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 ∧ qAd a b c d *ᵥ e1 = u := by
  have hdot : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := hu; simp only [dot3] at this; linear_combination this
  by_cases h0 : u 0 + 1 = 0
  · have hu0 : u 0 = -1 := by linear_combination h0
    have hu12 : u 1 ^ 2 + u 2 ^ 2 = 0 := by
      linear_combination hdot - (u 0 - 1) * h0
    refine ⟨-u 2 / 2, u 1 / 2, 1, 0, ?_, ?_⟩
    · linear_combination hu12 / 4
    · rw [qAd_mulVec_e1]
      ext i; fin_cases i
      · show (-u 2 / 2) ^ 2 + (u 1 / 2) ^ 2 - 1 ^ 2 - 0 ^ 2 = u 0
        linear_combination hu12 / 4 - hu0
      · show 2 * (u 1 / 2 * 1 + -u 2 / 2 * 0) = u 1
        ring
      · show 2 * (u 1 / 2 * 0 - -u 2 / 2 * 1) = u 2
        ring
  · obtain ⟨s, hs⟩ := exists_sqrt (2 * (u 0 + 1))⁻¹
    have hs' : s ^ 2 * (2 * (u 0 + 1)) = 1 := by
      rw [hs]; exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero h0)
    refine ⟨0, (u 0 + 1) * s, u 1 * s, u 2 * s, ?_, ?_⟩
    · linear_combination s ^ 2 * hdot + hs'
    · rw [qAd_mulVec_e1]
      ext i; fin_cases i
      · show 0 ^ 2 + ((u 0 + 1) * s) ^ 2 - (u 1 * s) ^ 2 - (u 2 * s) ^ 2 = u 0
        linear_combination -s ^ 2 * hdot + u 0 * hs'
      · show 2 * ((u 0 + 1) * s * (u 1 * s) + 0 * (u 2 * s)) = u 1
        linear_combination u 1 * hs'
      · show 2 * ((u 0 + 1) * s * (u 2 * s) - 0 * (u 1 * s)) = u 2
        linear_combination u 2 * hs'

lemma exists_qAd_nv (u : Fin 3 → ℂ) (hu0 : u ≠ 0) (hud : dot3 u u = 0) :
    ∃ a b c d : ℂ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 ∧
      ∃ lam : ℂ, lam ≠ 0 ∧ qAd a b c d *ᵥ nv = lam • u := by
  -- Find a unit vector w orthogonal to u
  have hex_w : ∃ w : Fin 3 → ℂ, dot3 w w = 1 ∧ dot3 w u = 0 := by
    by_cases h2 : u 2 ≠ 0
    · refine ⟨![Complex.I * u 1 / u 2, -Complex.I * u 0 / u 2, 0], ?_, ?_⟩
      · have hdot : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 0 := by simpa [dot3, sq] using hud
        simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [h2]
        have hi : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -hdot + (u 0 ^ 2 + u 1 ^ 2) * hi
      · simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [h2]; ring
    · push_neg at h2
      refine ⟨e3, ?_, ?_⟩
      · simp [dot3, e3]
      · simp [dot3, e3, h2]
  obtain ⟨w, hww, hwu⟩ := hex_w
  obtain ⟨a, b, c, d, hq, hqe1⟩ := exists_qAd_e1 w hww
  set P := qAd a b c d
  have hP : Pᵀ * P = 1 := qAd_orth hq
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  set v := Pᵀ *ᵥ u
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hu0
    calc u = (P * Pᵀ) *ᵥ u := by rw [hP', Matrix.one_mulVec]
      _ = P *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv0, Matrix.mulVec_zero]
  have hv0 : v 0 = 0 := by
    have h1 : dot3 e1 v = dot3 (P *ᵥ e1) (P *ᵥ v) := (orth_dot3 hP e1 v).symm
    have hPv : P *ᵥ v = u := by rw [Matrix.mulVec_mulVec, hP', Matrix.one_mulVec]
    rw [hqe1, hPv, hwu] at h1
    simpa [dot3, e1] using h1
  have hv_dot : dot3 v v = 0 := by
    have h1 := orth_dot3 hP v v
    have hPv : P *ᵥ v = u := by rw [Matrix.mulVec_mulVec, hP', Matrix.one_mulVec]
    rw [hPv, hud] at h1
    exact h1.symm
  have hv12 : v 1 ^ 2 + v 2 ^ 2 = 0 := by
    have hdot : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by simpa [dot3, sq] using hv_dot
    rw [hv0] at hdot; linear_combination hdot
  have hv1_ne : v 1 ≠ 0 := by
    intro h1
    rw [h1, zero_pow two_ne_zero, zero_add] at hv12
    have h2 : v 2 = 0 := by simpa using hv12
    apply hv_ne; ext i; fin_cases i <;> simp [hv0, h1, h2]
  have hfac : (v 2 - Complex.I * v 1) * (v 2 + Complex.I * v 1) = 0 := by
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hv12 - v 1 ^ 2 * hi
  rcases mul_eq_zero.mp hfac with hplus | hminus
  · have hv2 : v 2 = Complex.I * v 1 := sub_eq_zero.mp hplus
    have hvnv : v = v 1 • nv := by
      ext i; fin_cases i <;> simp [nv, hv0, hv2] <;> ring
    refine ⟨a, b, c, d, hq, (v 1)⁻¹, inv_ne_zero hv1_ne, ?_⟩
    have hPv : P *ᵥ v = u := by rw [Matrix.mulVec_mulVec, hP', Matrix.one_mulVec]
    rw [hvnv, Matrix.mulVec_smul] at hPv
    rw [← hPv, smul_smul, inv_mul_cancel₀ hv1_ne, one_smul]
  · have hv2 : v 2 = -(Complex.I * v 1) := by linear_combination hminus
    -- Multiply by q2 = (0, 0, 1, 0), which sends nv = (0, 1, I) to (0, 1, -I)
    have hq2 : (0 : ℂ) ^ 2 + 0 ^ 2 + 1 ^ 2 + 0 ^ 2 = 1 := by norm_num
    have hmul := qAd_mul_qAd a b c d 0 0 1 0
    have hnorm := qMul_norm hq hq2
    refine ⟨_, _, _, _, hnorm, (v 1)⁻¹, inv_ne_zero hv1_ne, ?_⟩
    rw [← hmul, ← Matrix.mulVec_mulVec]
    have hq2nv : qAd 0 0 1 0 *ᵥ nv = ![0, 1, -Complex.I] := by
      ext i; fin_cases i <;> simp [qAd, nv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hq2nv]
    have hvnv : v = v 1 • ![0, 1, -Complex.I] := by
      ext i; fin_cases i <;> simp [hv0, hv2] <;> ring
    have hPv : P *ᵥ v = u := by rw [Matrix.mulVec_mulVec, hP', Matrix.one_mulVec]
    rw [hvnv, Matrix.mulVec_smul] at hPv
    rw [← hPv, smul_smul, inv_mul_cancel₀ hv1_ne, one_smul]

-- ============================================================================
-- Section 4: Subalgebras and ideals of (C^3, cross)
-- ============================================================================

lemma cross_ne_zero_of_linIndep {u v : Fin 3 → ℂ}
    (hli : LinearIndependent ℂ ![u, v]) : cross u v ≠ 0 := by
  intro hcr
  have h0 : u 1 * v 2 = u 2 * v 1 := sub_eq_zero.mp (congr_fun hcr 0)
  have h1 : u 2 * v 0 = u 0 * v 2 := sub_eq_zero.mp (congr_fun hcr 1)
  have h2 : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp (congr_fun hcr 2)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have := hli.ne_zero 0
    simp [hu0] at this
  have hdep : ∃ c : ℂ, v = c • u := by
    have key : ∀ k : ℂ, v 0 = k * u 0 → v 1 = k * u 1 → v 2 = k * u 2 → v = k • u := by
      intro k e0 e1 e2
      ext i; fin_cases i
      · exact e0
      · exact e1
      · exact e2
    by_cases hu0 : u 0 = 0
    · by_cases hu1 : u 1 = 0
      · have hu2 : u 2 ≠ 0 := by
          intro h; apply hu_ne; ext i; fin_cases i
          · exact hu0
          · exact hu1
          · exact h
        refine ⟨v 2 / u 2, key _ ?_ ?_ ?_⟩
        · rw [div_mul_eq_mul_div, eq_div_iff hu2]; linear_combination h1
        · rw [div_mul_eq_mul_div, eq_div_iff hu2]; linear_combination -h0
        · rw [div_mul_cancel₀ _ hu2]
      · refine ⟨v 1 / u 1, key _ ?_ ?_ ?_⟩
        · rw [div_mul_eq_mul_div, eq_div_iff hu1]; linear_combination -h2
        · rw [div_mul_cancel₀ _ hu1]
        · rw [div_mul_eq_mul_div, eq_div_iff hu1]; linear_combination h0
    · refine ⟨v 0 / u 0, key _ ?_ ?_ ?_⟩
      · rw [div_mul_cancel₀ _ hu0]
      · rw [div_mul_eq_mul_div, eq_div_iff hu0]; linear_combination h2
      · rw [div_mul_eq_mul_div, eq_div_iff hu0]; linear_combination -h1
  obtain ⟨c, hc⟩ := hdep
  have hsum := Fintype.linearIndependent_iff.mp hli ![c, -1] (by
    simp [Fin.sum_univ_two, hc])
  have hneg := hsum 1
  simp at hneg

lemma exists_qAd_borel (W : Submodule ℂ (Fin 3 → ℂ)) (hW : Module.finrank ℂ W = 2)
    (hcross : ∀ u ∈ W, ∀ v ∈ W, cross u v ∈ W) :
    ∃ a b c d : ℂ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 ∧
      W = (Submodule.span ℂ {hv, nv}).map (Matrix.toLin' (qAd a b c d)) := by
  -- Pick a basis {x, y} of W
  let bW := Module.finBasisOfFinrankEq ℂ W hW
  set x : Fin 3 → ℂ := (bW 0).val
  set y : Fin 3 → ℂ := (bW 1).val
  have hxW : x ∈ W := (bW 0).property
  have hyW : y ∈ W := (bW 1).property
  have hxy_li : LinearIndependent ℂ ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • bW 0 + g 1 • bW 1 = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_two, x, y] using hg
    have h01 := Fintype.linearIndependent_iff.mp bW.linearIndependent g (by
      simpa [Fin.sum_univ_two] using hg')
    exact h01 i
  set n := cross x y
  have hnW : n ∈ W := hcross x hxW y hyW
  have hn_ne : n ≠ 0 := cross_ne_zero_of_linIndep hxy_li
  have hnx : dot3 n x = 0 := dot3_cross_left x y
  have hny : dot3 n y = 0 := dot3_cross_right x y
  have hn_orth : ∀ w ∈ W, dot3 n w = 0 := by
    intro w hw
    have hw_rep : ⟨w, hw⟩ = bW.repr ⟨w, hw⟩ 0 • bW 0 + bW.repr ⟨w, hw⟩ 1 • bW 1 := by
      have := (bW.sum_repr ⟨w, hw⟩).symm
      rw [Fin.sum_univ_two] at this
      exact this
    have hw_val : w = bW.repr ⟨w, hw⟩ 0 • x + bW.repr ⟨w, hw⟩ 1 • y := congr_arg Subtype.val hw_rep
    rw [hw_val, dot3_add_right, dot3_smul_right, dot3_smul_right, hnx, hny]
    ring
  have hnn : dot3 n n = 0 := hn_orth n hnW
  -- Pick h in W not in span{n}
  have hex_h : ∃ h ∈ W, LinearIndependent ℂ ![h, n] := by
    by_cases hx_dep : ∃ c : ℂ, x = c • n
    · refine ⟨y, hyW, ?_⟩
      obtain ⟨c, hxc⟩ := hx_dep
      have hx_ne : x ≠ 0 := by
        have := hxy_li.ne_zero 0; simpa using this
      have hc0 : c ≠ 0 := by
        intro hc; apply hx_ne; rw [hxc, hc, zero_smul]
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • y + g 1 • n = 0 := by simpa [Fin.sum_univ_two] using hg
      have hlin := Fintype.linearIndependent_iff.mp hxy_li ![(g 1 / c), g 0] (by
        rw [Fin.sum_univ_two]
        show (g 1 / c) • x + g 0 • y = 0
        have hx2 : (g 1 / c) • x = g 1 • n := by
          rw [hxc, smul_smul, div_mul_cancel₀ _ hc0]
        rw [hx2, add_comm]
        exact h0)
      have hl0 : g 1 / c = 0 := hlin 0
      have hl1 : g 0 = 0 := hlin 1
      have hg1 : g 1 = 0 := (div_eq_zero_iff.mp hl0).resolve_right hc0
      intro i; fin_cases i
      · exact hl1
      · exact hg1
    · refine ⟨x, hxW, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • x + g 1 • n = 0 := by simpa [Fin.sum_univ_two] using hg
      by_cases hg0 : g 0 = 0
      · rw [hg0, zero_smul, zero_add] at h0
        have hg1 : g 1 = 0 := (smul_eq_zero.mp h0).resolve_right hn_ne
        intro i; fin_cases i <;> simp [hg0, hg1]
      · exfalso; apply hx_dep
        refine ⟨-g 1 / g 0, ?_⟩
        have h1 : g 0 • x = (-g 1) • n := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
        calc x = (g 0)⁻¹ • (g 0 • x) := by rw [smul_smul, inv_mul_cancel₀ hg0, one_smul]
          _ = (g 0)⁻¹ • ((-g 1) • n) := by rw [h1]
          _ = (-g 1 / g 0) • n := by rw [smul_smul, div_eq_inv_mul]
  obtain ⟨h, hhW, hhn_li⟩ := hex_h
  have hnh : dot3 n h = 0 := hn_orth h hhW
  have hhn_dot : dot3 h n = 0 := by rw [dot3_comm]; exact hnh
  -- {h, n} spans W because finrank W = 2
  have hspan_hn : Submodule.span ℂ {h, n} = W := by
    have hle : Submodule.span ℂ {h, n} ≤ W := by
      rw [Submodule.span_le]; rintro z (rfl | rfl) <;> assumption
    have hfin : Module.finrank ℂ (Submodule.span ℂ {h, n}) = 2 := by
      have hrange : Set.range ![h, n] = {h, n} := by
        ext z; simp [Fin.exists_fin_two]; tauto
      rw [← hrange, finrank_span_eq_card hhn_li, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hcrW : cross h n ∈ Submodule.span ℂ {h, n} := by
    rw [hspan_hn]; exact hcross h hhW n hnW
  rw [Submodule.mem_span_pair] at hcrW
  obtain ⟨α, β, hab⟩ := hcrW
  -- cross h n = α • h + β • n
  have hcr_eq : cross h n = α • h + β • n := hab.symm
  -- Compute cross h (cross h n) two ways
  have hcc1 : cross h (cross h n) = -(dot3 h h) • n := by
    rw [cross_cross, hhn_dot, zero_smul, zero_sub, neg_smul]
  have hcc2 : cross h (cross h n) = (β * α) • h + (β * β) • n := by
    rw [hcr_eq, cross_add_right, cross_smul_right, cross_smul_right, cross_self, smul_zero,
      zero_add, hcr_eq, smul_add, smul_smul, smul_smul]
  have hcoeff := Fintype.linearIndependent_iff.mp hhn_li ![β * α, β * β + dot3 h h] (by
    rw [Fin.sum_univ_two]
    show (β * α) • h + (β * β + dot3 h h) • n = 0
    have e : (β * α) • h + (β * β) • n = (-(dot3 h h)) • n := by rw [← hcc2, ← hcc1]
    rw [add_smul, ← add_assoc, e, neg_smul, neg_add_cancel])
  have hba : β * α = 0 := hcoeff 0
  have hbb : β * β + dot3 h h = 0 := hcoeff 1
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    rw [hβ0, zero_smul, add_zero] at hcr_eq
    have hα_ne : α ≠ 0 := by
      intro hα0
      rw [hα0, zero_smul] at hcr_eq
      exact cross_ne_zero_of_linIndep hhn_li hcr_eq
    have hnc1 : cross n (cross h n) = 0 := by
      rw [cross_cross, hnn, hnh, zero_smul, zero_smul, sub_self]
    have hnc2 : cross n (cross h n) = (-(α * α)) • h := by
      rw [hcr_eq, cross_smul_right, cross_anticomm, hcr_eq, smul_neg, smul_smul, neg_smul]
    rw [hnc2] at hnc1
    have hh_ne : h ≠ 0 := by
      have := hhn_li.ne_zero 0; simpa using this
    have := (smul_eq_zero.mp hnc1).resolve_right hh_ne
    exact hα_ne (mul_self_eq_zero.mp (neg_eq_zero.mp this))
  have hα0 : α = 0 := (mul_eq_zero.mp hba).resolve_left hβ_ne
  rw [hα0, zero_smul, zero_add] at hcr_eq
  -- Normalize h' = (-1 / β) • h so cross h' n = -n and dot3 h' h' = -1
  set h' := (-1 / β) • h
  have hcr' : cross h' n = -n := by
    simp only [h', cross_smul_left, hcr_eq, smul_smul]
    have : -1 / β * β = -1 := by field_simp [hβ_ne]
    rw [this, neg_one_smul]
  have hh'h' : dot3 h' h' = -1 := by
    simp only [h', dot3_smul_left, dot3_smul_right]
    have hhh : dot3 h h = -(β * β) := eq_neg_of_add_eq_zero_right hbb
    rw [hhh]; field_simp [hβ_ne]
  have hh'n : dot3 h' n = 0 := by simp [h', dot3_smul_left, hhn_dot]
  -- Set e0 = I • h', so dot3 e0 e0 = 1 and dot3 e0 n = 0
  set e0 := Complex.I • h'
  have he0_unit : dot3 e0 e0 = 1 := by
    simp only [e0, dot3_smul_left, dot3_smul_right, hh'h']
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -hi
  obtain ⟨a, b, c, d, hq, hqe1⟩ := exists_qAd_e1 e0 he0_unit
  set P := qAd a b c d
  have hP : Pᵀ * P = 1 := qAd_orth hq
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  have hPhv : P *ᵥ hv = h' := by
    have hhv_e1 : hv = (-Complex.I) • e1 := by ext i; fin_cases i <;> simp [hv, e1]
    rw [hhv_e1, Matrix.mulVec_smul, hqe1]
    simp only [e0, smul_smul]
    have hi : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hi, one_smul]
  -- Check v = Pᵀ *ᵥ n is a nonzero multiple of nv
  set v := Pᵀ *ᵥ n
  have hPv : P *ᵥ v = n := by rw [Matrix.mulVec_mulVec, hP', Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := by
    intro hv0; rw [hv0, Matrix.mulVec_zero] at hPv; exact hn_ne hPv.symm
  have hcr_hv_v : cross hv v = -v := by
    have h1 := qAd_cross hq hv v
    rw [hPhv, hPv, hcr'] at h1
    have h2 : P *ᵥ cross hv v = P *ᵥ (-v) := by rw [Matrix.mulVec_neg, hPv, ← h1]
    have := congr_arg (fun z => Pᵀ *ᵥ z) h2
    simpa [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec] using this
  have hv0 : v 0 = 0 := by
    have := congr_fun hcr_hv_v 0
    simp [cross, hv] at this
    exact this
  have hv2 : v 2 = Complex.I * v 1 := by
    have := congr_fun hcr_hv_v 2
    simp [cross, hv] at this
    linear_combination -this
  have hv1_ne : v 1 ≠ 0 := by
    intro h1
    apply hv_ne; ext i; fin_cases i <;> simp [hv0, h1, hv2]
  have hvnv : v = v 1 • nv := by
    ext i; fin_cases i <;> simp [nv, hv0, hv2] <;> ring
  have hPnv : P *ᵥ nv = (v 1)⁻¹ • n := by
    rw [hvnv, Matrix.mulVec_smul] at hPv
    rw [← hPv, smul_smul, inv_mul_cancel₀ hv1_ne, one_smul]
  refine ⟨a, b, c, d, hq, ?_⟩
  show W = (Submodule.span ℂ {hv, nv}).map (Matrix.toLin' P)
  rw [← hspan_hn]
  have hmul : -β * (-1 / β) = 1 := by field_simp
  have hh_eq : h = (-β) • h' := by
    simp only [h', smul_smul]; rw [hmul, one_smul]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z (hz | hz)
    · refine ⟨(-β) • hv, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), ?_⟩
      rw [Matrix.toLin'_apply, Matrix.mulVec_smul, hPhv, hz, ← hh_eq]
    · have hz' : z = n := hz
      refine ⟨v 1 • nv, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), ?_⟩
      rw [Matrix.toLin'_apply, Matrix.mulVec_smul, hPnv, smul_smul, mul_inv_cancel₀ hv1_ne,
        one_smul, hz']
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro z (hz | hz)
    · have hz' : z = hv := hz
      show P *ᵥ z ∈ Submodule.span ℂ {h, n}
      rw [hz', hPhv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have hz' : z = nv := hz
      show P *ᵥ z ∈ Submodule.span ℂ {h, n}
      rw [hz', hPnv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma no_1d_ideal (V : Submodule ℂ (Fin 3 → ℂ)) (hV : Module.finrank ℂ V = 1)
    (hinv : ∀ u : Fin 3 → ℂ, ∀ v ∈ V, cross u v ∈ V) : False := by
  let bV := Module.finBasisOfFinrankEq ℂ V hV
  set v : Fin 3 → ℂ := (bV 0).val
  have hvV : v ∈ V := (bV 0).property
  have hv_ne : v ≠ 0 := by
    intro h0
    have := bV.ne_zero 0
    apply this; exact Subtype.ext h0
  have hmem : ∀ w ∈ V, ∃ c : ℂ, w = c • v := fun w hw => by
    refine ⟨bV.repr ⟨w, hw⟩ 0, ?_⟩
    have := (bV.sum_repr ⟨w, hw⟩).symm
    simpa [Fin.sum_univ_one, v] using congr_arg Subtype.val this
  obtain ⟨c1, hc1⟩ := hmem (cross e1 v) (hinv e1 v hvV)
  obtain ⟨c2, hc2⟩ := hmem (cross e2 v) (hinv e2 v hvV)
  obtain ⟨c3, hc3⟩ := hmem (cross e3 v) (hinv e3 v hvV)
  have h10 : 0 = c1 * v 0 := by simpa [cross, e1] using congr_fun hc1 0
  have h11 : -v 2 = c1 * v 1 := by simpa [cross, e1] using congr_fun hc1 1
  have h12 : v 1 = c1 * v 2 := by simpa [cross, e1] using congr_fun hc1 2
  have h20 : v 2 = c2 * v 0 := by simpa [cross, e2] using congr_fun hc2 0
  have h21 : 0 = c2 * v 1 := by simpa [cross, e2] using congr_fun hc2 1
  have h22 : -v 0 = c2 * v 2 := by simpa [cross, e2] using congr_fun hc2 2
  have h30 : -v 1 = c3 * v 0 := by simpa [cross, e3] using congr_fun hc3 0
  have h31 : v 0 = c3 * v 1 := by simpa [cross, e3] using congr_fun hc3 1
  have h32 : 0 = c3 * v 2 := by simpa [cross, e3] using congr_fun hc3 2
  by_cases hv0 : v 0 ≠ 0
  · have hc10 : c1 = 0 := (mul_eq_zero.mp h10.symm).resolve_right hv0
    rw [hc10, zero_mul] at h11 h12
    have hv20 : v 2 = 0 := neg_eq_zero.mp h11
    rw [hv20, mul_zero] at h22
    exact hv0 (neg_eq_zero.mp h22)
  · push_neg at hv0
    by_cases hv1 : v 1 ≠ 0
    · have hc20 : c2 = 0 := (mul_eq_zero.mp h21.symm).resolve_right hv1
      rw [hc20, zero_mul] at h20
      rw [hv0, mul_zero] at h30
      exact hv1 (neg_eq_zero.mp h30)
    · push_neg at hv1
      have hv2 : v 2 ≠ 0 := by
        intro h2; apply hv_ne; ext i; fin_cases i <;> simp [hv0, hv1, h2]
      rw [hv1, mul_zero] at h11
      exact hv2 (neg_eq_zero.mp h11)

lemma no_2d_ideal (W : Submodule ℂ (Fin 3 → ℂ)) (hW : Module.finrank ℂ W = 2)
    (hinv : ∀ u : Fin 3 → ℂ, ∀ v ∈ W, cross u v ∈ W) : False := by
  obtain ⟨a, b, c, d, hq, hWeq⟩ :=
    exists_qAd_borel W hW (fun u _ v hv => hinv u v hv)
  set P := qAd a b c d
  have hP : Pᵀ * P = 1 := qAd_orth hq
  -- cross (P *ᵥ ![0, 1, -I]) (P *ᵥ hv) = P *ᵥ (cross ![0, 1, -I] hv) ∈ W
  have hhvW : P *ᵥ hv ∈ W := by
    rw [hWeq]
    exact ⟨hv, Submodule.subset_span (by simp), rfl⟩
  have hmem : P *ᵥ cross ![0, 1, -Complex.I] hv ∈ W := by
    rw [← qAd_cross hq]
    exact hinv _ _ hhvW
  rw [hWeq] at hmem
  obtain ⟨z, hz, hPz⟩ := hmem
  have hz_eq : z = cross ![0, 1, -Complex.I] hv := by
    have := congr_arg (fun w => Pᵀ *ᵥ w) hPz
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec] using this
  rw [SetLike.mem_coe, hz_eq, Submodule.mem_span_pair] at hz
  obtain ⟨α, β, hab⟩ := hz
  have h1 := congr_fun hab 1
  have h2 := congr_fun hab 2
  simp [cross, hv, nv] at h1 h2
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hcomb : (2 : ℂ) = 0 := by
    linear_combination h1 - h2
  norm_num at hcomb

-- ============================================================================
-- Section 5: Canonical subalgebras: explicit spans, finranks, and non-conjugacy
-- ============================================================================

lemma lieSpan_toSubmodule_eq_span {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (s : Set L) (hclosed : ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ s,
      ⁅x, y⁆ ∈ Submodule.span ℂ s) :
    (LieSubalgebra.lieSpan ℂ L s).toSubmodule = Submodule.span ℂ s := by
  apply le_antisymm
  · let K : LieSubalgebra ℂ L :=
      { Submodule.span ℂ s with
        lie_mem' := fun hx hy => hclosed _ hx _ hy }
    have hle : LieSubalgebra.lieSpan ℂ L s ≤ K := by
      rw [LieSubalgebra.lieSpan_le]
      exact Submodule.subset_span
    exact hle
  · rw [Submodule.span_le]
    exact LieSubalgebra.subset_lieSpan

lemma span_closed_of_gen {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (s : Set L) (hgen : ∀ x ∈ s, ∀ y ∈ s, ⁅x, y⁆ ∈ Submodule.span ℂ s) :
    ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ s, ⁅x, y⁆ ∈ Submodule.span ℂ s := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb => exact hgen a ha b hb
    | zero => simp
    | add b₁ b₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c b _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add a₁ a₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c a _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

lemma canonO4_0_toSubmodule :
    (canonO4 0).toSubmodule =
      Submodule.span ℂ {phi4Mat e1 0, phi4Mat e2 0, phi4Mat e3 0, phi4Mat 0 e1} := by
  change (LieSubalgebra.lieSpan ℂ (o 4) {phi4Mat e1 0, phi4Mat e2 0, phi4Mat e3 0, phi4Mat 0 e1}).toSubmodule = _
  apply lieSpan_toSubmodule_eq_span
  apply span_closed_of_gen
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
    simp only [phi4Mat_lie, cross_self, cross_zero_left, cross_zero_right,
      cross_e1_e2, cross_e2_e3, cross_e3_e1, phi4Mat_zero, zero_mem]
  · exact Submodule.subset_span (by simp)
  · rw [cross_anticomm, cross_e3_e1]
    have : phi4Mat (-e2) 0 = (-1 : ℂ) • phi4Mat e2 0 := by rw [← phi4Mat_smul]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [cross_anticomm, cross_e1_e2]
    have : phi4Mat (-e3) 0 = (-1 : ℂ) • phi4Mat e3 0 := by rw [← phi4Mat_smul]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)
  · rw [cross_anticomm, cross_e2_e3]
    have : phi4Mat (-e1) 0 = (-1 : ℂ) • phi4Mat e1 0 := by rw [← phi4Mat_smul]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma canonO4_1_toSubmodule :
    (canonO4 1).toSubmodule =
      Submodule.span ℂ {phi4Mat e1 0, phi4Mat e2 0, phi4Mat e3 0, phi4Mat 0 nv} := by
  change (LieSubalgebra.lieSpan ℂ (o 4) {phi4Mat e1 0, phi4Mat e2 0, phi4Mat e3 0, phi4Mat 0 nv}).toSubmodule = _
  apply lieSpan_toSubmodule_eq_span
  apply span_closed_of_gen
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
    simp only [phi4Mat_lie, cross_self, cross_zero_left, cross_zero_right,
      cross_e1_e2, cross_e2_e3, cross_e3_e1, phi4Mat_zero, zero_mem]
  · exact Submodule.subset_span (by simp)
  · rw [cross_anticomm, cross_e3_e1]
    have : phi4Mat (-e2) 0 = (-1 : ℂ) • phi4Mat e2 0 := by rw [← phi4Mat_smul]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [cross_anticomm, cross_e1_e2]
    have : phi4Mat (-e3) 0 = (-1 : ℂ) • phi4Mat e3 0 := by rw [← phi4Mat_smul]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)
  · rw [cross_anticomm, cross_e2_e3]
    have : phi4Mat (-e1) 0 = (-1 : ℂ) • phi4Mat e1 0 := by rw [← phi4Mat_smul]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma canonO4_2_toSubmodule :
    (canonO4 2).toSubmodule =
      Submodule.span ℂ {phi4Mat hv 0, phi4Mat nv 0, phi4Mat 0 hv, phi4Mat 0 nv} := by
  change (LieSubalgebra.lieSpan ℂ (o 4) {phi4Mat hv 0, phi4Mat nv 0, phi4Mat 0 hv, phi4Mat 0 nv}).toSubmodule = _
  apply lieSpan_toSubmodule_eq_span
  apply span_closed_of_gen
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
    simp only [phi4Mat_lie, cross_self, cross_zero_left, cross_zero_right,
      cross_hv_nv, phi4Mat_zero, zero_mem]
  · have : phi4Mat (-nv) 0 = (-1 : ℂ) • phi4Mat nv 0 := by rw [← phi4Mat_smul]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [cross_anticomm, cross_hv_nv, neg_neg]
    exact Submodule.subset_span (by simp)
  · have : phi4Mat 0 (-nv) = (-1 : ℂ) • phi4Mat 0 nv := by rw [← phi4Mat_smul]; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [cross_anticomm, cross_hv_nv, neg_neg]
    exact Submodule.subset_span (by simp)

lemma canonEuc_0_toSubmodule :
    (canonEuc 0).toSubmodule =
      Submodule.span ℂ {⟨hatMat e1, 0⟩, ⟨0, e1⟩, ⟨0, e2⟩, ⟨0, e3⟩} := by
  change (LieSubalgebra.lieSpan ℂ EucLie {⟨hatMat e1, 0⟩, ⟨0, e1⟩, ⟨0, e2⟩, ⟨0, e3⟩}).toSubmodule = _
  apply lieSpan_toSubmodule_eq_span
  apply span_closed_of_gen
  have hspan3 : ∀ v : Fin 3 → ℂ,
      (⟨0, v⟩ : EucLie) ∈ Submodule.span ℂ ({⟨hatMat e1, 0⟩, ⟨0, e1⟩, ⟨0, e2⟩, ⟨0, e3⟩} : Set EucLie) := by
    intro v
    have hv_eq : (⟨0, v⟩ : EucLie) = v 0 • ⟨0, e1⟩ + v 1 • ⟨0, e2⟩ + v 2 • ⟨0, e3⟩ := by
      apply euclie_ext <;> simp
      ext i; fin_cases i <;> simp [e1, e2, e3]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
    change (⟨_, _⟩ : EucLie) ∈ _ <;>
    simp only [hatMat_lie, cross_self, hatMat_zero, lie_self, zero_lie, lie_zero] <;>
    exact hspan3 _

lemma canonEuc_1_toSubmodule :
    (canonEuc 1).toSubmodule =
      Submodule.span ℂ {⟨hatMat nv, 0⟩, ⟨0, e1⟩, ⟨0, e2⟩, ⟨0, e3⟩} := by
  change (LieSubalgebra.lieSpan ℂ EucLie {⟨hatMat nv, 0⟩, ⟨0, e1⟩, ⟨0, e2⟩, ⟨0, e3⟩}).toSubmodule = _
  apply lieSpan_toSubmodule_eq_span
  apply span_closed_of_gen
  have hspan3 : ∀ v : Fin 3 → ℂ,
      (⟨0, v⟩ : EucLie) ∈ Submodule.span ℂ ({⟨hatMat nv, 0⟩, ⟨0, e1⟩, ⟨0, e2⟩, ⟨0, e3⟩} : Set EucLie) := by
    intro v
    have hv_eq : (⟨0, v⟩ : EucLie) = v 0 • ⟨0, e1⟩ + v 1 • ⟨0, e2⟩ + v 2 • ⟨0, e3⟩ := by
      apply euclie_ext <;> simp
      ext i; fin_cases i <;> simp [e1, e2, e3]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
    change (⟨_, _⟩ : EucLie) ∈ _ <;>
    simp only [hatMat_lie, cross_self, hatMat_zero, lie_self, zero_lie, lie_zero] <;>
    exact hspan3 _

lemma euc_lie_hat (u a w b : Fin 3 → ℂ) :
    ⁅(⟨hatMat u, a⟩ : EucLie), (⟨hatMat w, b⟩ : EucLie)⁆ =
      ⟨hatMat (cross u w), cross u b - cross w a⟩ := by
  apply euclie_ext
  · exact hatMat_lie u w
  · show (hatMat u).val *ᵥ b - (hatMat w).val *ᵥ a = _
    rw [hatMat_mulVec, hatMat_mulVec]

lemma cross_borel (p q p' q' : ℂ) :
    cross (p • hv + q • nv) (p' • hv + q' • nv) = (0 : ℂ) • hv + (q * p' - p * q') • nv := by
  simp only [cross_add_left, cross_add_right, cross_smul_left, cross_smul_right, cross_self,
    cross_hv_nv, cross_nv_hv]
  module

lemma canonEuc_2_toSubmodule :
    (canonEuc 2).toSubmodule =
      Submodule.span ℂ {⟨hatMat hv, 0⟩, ⟨hatMat nv, 0⟩, ⟨0, hv⟩, ⟨0, nv⟩} := by
  change (LieSubalgebra.lieSpan ℂ EucLie {⟨hatMat hv, 0⟩, ⟨hatMat nv, 0⟩, ⟨0, hv⟩, ⟨0, nv⟩}).toSubmodule = _
  apply lieSpan_toSubmodule_eq_span
  apply span_closed_of_gen
  have hmem : ∀ p q r s : ℂ, (⟨hatMat (p • hv + q • nv), r • hv + s • nv⟩ : EucLie) ∈
      Submodule.span ℂ ({⟨hatMat hv, 0⟩, ⟨hatMat nv, 0⟩, ⟨0, hv⟩, ⟨0, nv⟩} : Set EucLie) := by
    intro p q r s
    have he : (⟨hatMat (p • hv + q • nv), r • hv + s • nv⟩ : EucLie) =
        p • ⟨hatMat hv, 0⟩ + q • ⟨hatMat nv, 0⟩ + r • ⟨0, hv⟩ + s • ⟨0, nv⟩ := by
      apply euclie_ext
      · simp [hatMat_add, hatMat_smul]
      · simp
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have key : ∀ x ∈ ({⟨hatMat hv, 0⟩, ⟨hatMat nv, 0⟩, ⟨0, hv⟩, ⟨0, nv⟩} : Set EucLie),
      ∃ p q r s : ℂ, x = ⟨hatMat (p • hv + q • nv), r • hv + s • nv⟩ := by
    rintro x (hx | hx | hx | hx)
    · exact ⟨1, 0, 0, 0, by rw [hx]; simp⟩
    · exact ⟨0, 1, 0, 0, by rw [hx]; simp⟩
    · exact ⟨0, 0, 1, 0, by rw [hx]; simp [hatMat_zero]⟩
    · exact ⟨0, 0, 0, 1, by rw [Set.mem_singleton_iff.mp hx]; simp [hatMat_zero]⟩
  intro x hx y hy
  obtain ⟨p, q, r, s, hxe⟩ := key x hx
  obtain ⟨p', q', r', s', hye⟩ := key y hy
  rw [hxe, hye, euc_lie_hat, cross_borel, cross_borel, cross_borel]
  have e2 : (0 : ℂ) • hv + (q * r' - p * s') • nv - ((0 : ℂ) • hv + (q' * r - p' * s) • nv) =
      (0 : ℂ) • hv + (q * r' - p * s' - (q' * r - p' * s)) • nv := by module
  rw [e2]
  exact hmem _ _ _ _

lemma finrank_span_four {E : Type*} [AddCommGroup E] [Module ℂ E]
    (v0 v1 v2 v3 : E) (hli : LinearIndependent ℂ ![v0, v1, v2, v3]) :
    Module.finrank ℂ (Submodule.span ℂ ({v0, v1, v2, v3} : Set E)) = 4 := by
  have hrange : Set.range ![v0, v1, v2, v3] = {v0, v1, v2, v3} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi.symm
      · exact Or.inr (Or.inl hi.symm)
      · exact Or.inr (Or.inr (Or.inl hi.symm))
      · exact Or.inr (Or.inr (Or.inr hi.symm))
    · rintro (hz | hz | hz | hz)
      · exact ⟨0, hz.symm⟩
      · exact ⟨1, hz.symm⟩
      · exact ⟨2, hz.symm⟩
      · exact ⟨3, hz.symm⟩
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

lemma finrank_canonO4 (i : Fin 3) : Module.finrank ℂ (canonO4 i) = 4 := by
  fin_cases i
  · refine (LinearEquiv.ofEq _ _ canonO4_0_toSubmodule).finrank_eq.trans ?_
    apply finrank_span_four
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' := congr_arg phi4Equiv.symm hg
    simp only [map_sum, map_add, map_smul, map_zero, Fin.sum_univ_four] at hg'
    have h1 : g 0 • e1 + g 1 • e2 + g 2 • e3 = 0 := by
      have := congr_arg Prod.fst hg'
      simpa [phi4Equiv_symm_phi4Mat] using this
    have h2 : g 3 • e1 = 0 := by
      have := congr_arg Prod.snd hg'
      simpa [phi4Equiv_symm_phi4Mat] using this
    intro k; fin_cases k
    · simpa [e1, e2, e3] using congr_fun h1 0
    · simpa [e1, e2, e3] using congr_fun h1 1
    · simpa [e1, e2, e3] using congr_fun h1 2
    · simpa [e1] using congr_fun h2 0
  · refine (LinearEquiv.ofEq _ _ canonO4_1_toSubmodule).finrank_eq.trans ?_
    apply finrank_span_four
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' := congr_arg phi4Equiv.symm hg
    simp only [map_sum, map_add, map_smul, map_zero, Fin.sum_univ_four] at hg'
    have h1 : g 0 • e1 + g 1 • e2 + g 2 • e3 = 0 := by
      have := congr_arg Prod.fst hg'
      simpa [phi4Equiv_symm_phi4Mat] using this
    have h2 : g 3 • nv = 0 := by
      have := congr_arg Prod.snd hg'
      simpa [phi4Equiv_symm_phi4Mat] using this
    intro k; fin_cases k
    · simpa [e1, e2, e3] using congr_fun h1 0
    · simpa [e1, e2, e3] using congr_fun h1 1
    · simpa [e1, e2, e3] using congr_fun h1 2
    · simpa [nv] using congr_fun h2 1
  · refine (LinearEquiv.ofEq _ _ canonO4_2_toSubmodule).finrank_eq.trans ?_
    apply finrank_span_four
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' := congr_arg phi4Equiv.symm hg
    simp only [map_sum, map_add, map_smul, map_zero, Fin.sum_univ_four] at hg'
    have h1 : g 0 • hv + g 1 • nv = 0 := by
      have := congr_arg Prod.fst hg'
      simpa [phi4Equiv_symm_phi4Mat] using this
    have h2 : g 2 • hv + g 3 • nv = 0 := by
      have := congr_arg Prod.snd hg'
      simpa [phi4Equiv_symm_phi4Mat] using this
    intro k; fin_cases k
    · have := congr_fun h1 0; simp [hv, nv] at this; exact this
    · have := congr_fun h1 1; simp [hv, nv] at this; exact this
    · have := congr_fun h2 0; simp [hv, nv] at this; exact this
    · have := congr_fun h2 1; simp [hv, nv] at this; exact this

lemma finrank_canonEuc (i : Fin 3) : Module.finrank ℂ (canonEuc i) = 4 := by
  fin_cases i
  · refine (LinearEquiv.ofEq _ _ canonEuc_0_toSubmodule).finrank_eq.trans ?_
    apply finrank_span_four
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' := congr_arg eucEquiv.symm hg
    simp only [map_sum, map_smul, map_zero, Fin.sum_univ_four] at hg'
    have h1 : g 0 • e1 = 0 := by
      have hun0 : unhat 0 = 0 := by ext i; fin_cases i <;> simp [unhat]
      have hO : g 0 • hatMat e1 = 0 := by
        have := congr_arg EucLie.toO hg
        simpa [Fin.sum_univ_four] using this
      have := congr_arg unhat hO
      rwa [← hatMat_smul, unhat_hatMat, hun0] at this
    have h2 : g 1 • e1 + g 2 • e2 + g 3 • e3 = 0 := by
      have := congr_arg Prod.snd hg'
      simpa [eucEquiv] using this
    intro k; fin_cases k
    · simpa [e1] using congr_fun h1 0
    · simpa [e1, e2, e3] using congr_fun h2 0
    · simpa [e1, e2, e3] using congr_fun h2 1
    · simpa [e1, e2, e3] using congr_fun h2 2
  · refine (LinearEquiv.ofEq _ _ canonEuc_1_toSubmodule).finrank_eq.trans ?_
    apply finrank_span_four
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' := congr_arg eucEquiv.symm hg
    simp only [map_sum, map_smul, map_zero, Fin.sum_univ_four] at hg'
    have h1 : g 0 • nv = 0 := by
      have hun0 : unhat 0 = 0 := by ext i; fin_cases i <;> simp [unhat]
      have hO : g 0 • hatMat nv = 0 := by
        have := congr_arg EucLie.toO hg
        simpa [Fin.sum_univ_four] using this
      have := congr_arg unhat hO
      rwa [← hatMat_smul, unhat_hatMat, hun0] at this
    have h2 : g 1 • e1 + g 2 • e2 + g 3 • e3 = 0 := by
      have := congr_arg Prod.snd hg'
      simpa [eucEquiv] using this
    intro k; fin_cases k
    · simpa [nv] using congr_fun h1 1
    · simpa [e1, e2, e3] using congr_fun h2 0
    · simpa [e1, e2, e3] using congr_fun h2 1
    · simpa [e1, e2, e3] using congr_fun h2 2
  · refine (LinearEquiv.ofEq _ _ canonEuc_2_toSubmodule).finrank_eq.trans ?_
    apply finrank_span_four
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' := congr_arg eucEquiv.symm hg
    simp only [map_sum, map_smul, map_zero, Fin.sum_univ_four] at hg'
    have h1 : g 0 • hv + g 1 • nv = 0 := by
      have hun0 : unhat 0 = 0 := by ext i; fin_cases i <;> simp [unhat]
      have hO : g 0 • hatMat hv + g 1 • hatMat nv = 0 := by
        have := congr_arg EucLie.toO hg
        simpa [Fin.sum_univ_four] using this
      have := congr_arg unhat hO
      rwa [← hatMat_smul, ← hatMat_smul, ← hatMat_add, unhat_hatMat, hun0] at this
    have h2 : g 2 • hv + g 3 • nv = 0 := by
      have := congr_arg Prod.snd hg'
      simpa [eucEquiv] using this
    intro k; fin_cases k
    · have := congr_fun h1 0; simp [hv, nv] at this; exact this
    · have := congr_fun h1 1; simp [hv, nv] at this; exact this
    · have := congr_fun h2 0; simp [hv, nv] at this; exact this
    · have := congr_fun h2 1; simp [hv, nv] at this; exact this

lemma finrank_lieMap {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (H : LieSubalgebra ℂ L) (e : L ≃ₗ⁅ℂ⁆ L) :
    Module.finrank ℂ (H.map e.toLieHom) = Module.finrank ℂ H := by
  change Module.finrank ℂ (H.map e.toLieHom).toSubmodule = Module.finrank ℂ H.toSubmodule
  have hsub : (H.map e.toLieHom).toSubmodule = H.toSubmodule.map e.toLinearEquiv.toLinearMap := by
    ext x
    simp only [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map, Submodule.mem_map]
    rfl
  rw [hsub]
  exact LinearEquiv.finrank_map_eq e.toLinearEquiv H.toSubmodule

-- ============================================================================
-- Section 6: Pairwise non-conjugacy of canonical representatives
-- ============================================================================

lemma mem_canonO4_0_iff (A : o 4) :
    A ∈ canonO4 0 ↔ ∃ (u : Fin 3 → ℂ) (c : ℂ), A = phi4Mat u (c • e1) := by
  change A ∈ (canonO4 0).toSubmodule ↔ _
  rw [canonO4_0_toSubmodule]
  constructor
  · intro hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨e1, 0, by simp⟩
      · exact ⟨e2, 0, by simp⟩
      · exact ⟨e3, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp [phi4Mat_zero]⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨u1, c1, rfl⟩ := ihx
      obtain ⟨u2, c2, rfl⟩ := ihy
      exact ⟨u1 + u2, c1 + c2, by rw [add_smul, phi4Mat_add]⟩
    | smul r x _ ihx =>
      obtain ⟨u, c, rfl⟩ := ihx
      exact ⟨r • u, r * c, by rw [mul_smul, phi4Mat_smul]⟩
  · rintro ⟨u, c, rfl⟩
    have hu : phi4Mat u (c • e1) =
        u 0 • phi4Mat e1 0 + u 1 • phi4Mat e2 0 + u 2 • phi4Mat e3 0 + c • phi4Mat 0 e1 := by
      rw [← phi4Mat_smul, ← phi4Mat_smul, ← phi4Mat_smul, ← phi4Mat_smul,
        ← phi4Mat_add, ← phi4Mat_add, ← phi4Mat_add]
      congr 1
      · ext i; fin_cases i <;> simp [e1, e2, e3]
      · simp
    rw [hu]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma mem_canonO4_1_iff (A : o 4) :
    A ∈ canonO4 1 ↔ ∃ (u : Fin 3 → ℂ) (c : ℂ), A = phi4Mat u (c • nv) := by
  change A ∈ (canonO4 1).toSubmodule ↔ _
  rw [canonO4_1_toSubmodule]
  constructor
  · intro hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨e1, 0, by simp⟩
      · exact ⟨e2, 0, by simp⟩
      · exact ⟨e3, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp [phi4Mat_zero]⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨u1, c1, rfl⟩ := ihx
      obtain ⟨u2, c2, rfl⟩ := ihy
      exact ⟨u1 + u2, c1 + c2, by rw [add_smul, phi4Mat_add]⟩
    | smul r x _ ihx =>
      obtain ⟨u, c, rfl⟩ := ihx
      exact ⟨r • u, r * c, by rw [mul_smul, phi4Mat_smul]⟩
  · rintro ⟨u, c, rfl⟩
    have hu : phi4Mat u (c • nv) =
        u 0 • phi4Mat e1 0 + u 1 • phi4Mat e2 0 + u 2 • phi4Mat e3 0 + c • phi4Mat 0 nv := by
      rw [← phi4Mat_smul, ← phi4Mat_smul, ← phi4Mat_smul, ← phi4Mat_smul,
        ← phi4Mat_add, ← phi4Mat_add, ← phi4Mat_add]
      congr 1
      · ext i; fin_cases i <;> simp [e1, e2, e3]
      · simp
    rw [hu]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma mem_canonO4_2_iff (A : o 4) :
    A ∈ canonO4 2 ↔ ∃ a1 b1 a2 b2 : ℂ, A = phi4Mat (a1 • hv + b1 • nv) (a2 • hv + b2 • nv) := by
  change A ∈ (canonO4 2).toSubmodule ↔ _
  rw [canonO4_2_toSubmodule]
  constructor
  · intro hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨1, 0, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
      · exact ⟨0, 0, 0, 1, by simp⟩
    | zero => exact ⟨0, 0, 0, 0, by simp [phi4Mat_zero]⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨a1, b1, a2, b2, rfl⟩ := ihx
      obtain ⟨a1', b1', a2', b2', rfl⟩ := ihy
      refine ⟨a1 + a1', b1 + b1', a2 + a2', b2 + b2', ?_⟩
      rw [← phi4Mat_add]; congr 1 <;> (ext i; simp; ring)
    | smul r x _ ihx =>
      obtain ⟨a1, b1, a2, b2, rfl⟩ := ihx
      refine ⟨r * a1, r * b1, r * a2, r * b2, ?_⟩
      rw [← phi4Mat_smul]; congr 1 <;> (ext i; simp; ring)
  · rintro ⟨a1, b1, a2, b2, rfl⟩
    have hA : phi4Mat (a1 • hv + b1 • nv) (a2 • hv + b2 • nv) =
        a1 • phi4Mat hv 0 + b1 • phi4Mat nv 0 + a2 • phi4Mat 0 hv + b2 • phi4Mat 0 nv := by
      rw [← phi4Mat_smul, ← phi4Mat_smul, ← phi4Mat_smul, ← phi4Mat_smul,
        ← phi4Mat_add, ← phi4Mat_add, ← phi4Mat_add]
      congr 1 <;> simp
    rw [hA]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma canonO4_2_solvable :
    ∀ x ∈ canonO4 2, ∀ y ∈ canonO4 2, ∀ z ∈ canonO4 2, ∀ w ∈ canonO4 2,
      ⁅⁅x, y⁆, ⁅z, w⁆⁆ = 0 := by
  intro x hx y hy z hz w hw
  rw [mem_canonO4_2_iff] at hx hy hz hw
  obtain ⟨a1, b1, a2, b2, rfl⟩ := hx
  obtain ⟨c1, d1, c2, d2, rfl⟩ := hy
  obtain ⟨p1, q1, p2, q2, rfl⟩ := hz
  obtain ⟨r1, s1, r2, s2, rfl⟩ := hw
  have hcr : ∀ α β γ δ : ℂ, cross (α • hv + β • nv) (γ • hv + δ • nv) = (β * γ - α * δ) • nv := by
    intro α β γ δ
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    ext i; fin_cases i
    · simp [cross, hv, nv]; ring
    · simp [cross, hv, nv]; linear_combination (α * δ - β * γ) * hi
    · simp [cross, hv, nv]; ring
  simp only [phi4Mat_lie, hcr, cross_smul_left, cross_smul_right, cross_self, smul_zero,
    phi4Mat_zero]

lemma canonO4_0_not_solvable :
    ¬ (∀ x ∈ canonO4 0, ∀ y ∈ canonO4 0, ∀ z ∈ canonO4 0, ∀ w ∈ canonO4 0,
      ⁅⁅x, y⁆, ⁅z, w⁆⁆ = 0) := by
  intro h
  have h1 : phi4Mat e1 0 ∈ canonO4 0 := (mem_canonO4_0_iff _).mpr ⟨e1, 0, by simp⟩
  have h2 : phi4Mat e2 0 ∈ canonO4 0 := (mem_canonO4_0_iff _).mpr ⟨e2, 0, by simp⟩
  have h3 : phi4Mat e3 0 ∈ canonO4 0 := (mem_canonO4_0_iff _).mpr ⟨e3, 0, by simp⟩
  have h0 := h _ h1 _ h2 _ h2 _ h3
  simp only [phi4Mat_lie, cross_self, cross_e1_e2, cross_e2_e3, cross_e3_e1] at h0
  have := congr_arg (fun A => (phi4Inv A).1 1) h0
  rw [phi4Inv_phi4Mat] at this
  simp [e2, phi4Inv] at this

lemma canonO4_1_not_solvable :
    ¬ (∀ x ∈ canonO4 1, ∀ y ∈ canonO4 1, ∀ z ∈ canonO4 1, ∀ w ∈ canonO4 1,
      ⁅⁅x, y⁆, ⁅z, w⁆⁆ = 0) := by
  intro h
  have h1 : phi4Mat e1 0 ∈ canonO4 1 := (mem_canonO4_1_iff _).mpr ⟨e1, 0, by simp⟩
  have h2 : phi4Mat e2 0 ∈ canonO4 1 := (mem_canonO4_1_iff _).mpr ⟨e2, 0, by simp⟩
  have h3 : phi4Mat e3 0 ∈ canonO4 1 := (mem_canonO4_1_iff _).mpr ⟨e3, 0, by simp⟩
  have h0 := h _ h1 _ h2 _ h2 _ h3
  simp only [phi4Mat_lie, cross_self, cross_e1_e2, cross_e2_e3, cross_e3_e1] at h0
  have := congr_arg (fun A => (phi4Inv A).1 1) h0
  rw [phi4Inv_phi4Mat] at this
  simp [e2, phi4Inv] at this

lemma canonO4_0_ne_1 {P : Matrix (Fin 4) (Fin 4) ℂ} (hP : Pᵀ * P = 1) :
    canonO4 0 ≠ (canonO4 1).map (conjO P hP).toLieHom := by
  intro heq
  -- phi4Mat 0 e1 is central in canonO4 0 and has nonzero square
  have hA0 : phi4Mat 0 e1 ∈ canonO4 0 := (mem_canonO4_0_iff _).mpr ⟨0, 1, by simp⟩
  have hA1 : phi4Mat 0 e1 ∈ (canonO4 1).map (conjO P hP).toLieHom := by rwa [← heq]
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom] at hA1
  obtain ⟨B, hB1, hPB⟩ := hA1
  -- B is central in canonO4 1
  have hBcent : ∀ x ∈ canonO4 1, ⁅B, x⁆ = 0 := by
    intro x hx
    have hPx : conjO P hP x ∈ canonO4 0 := by
      rw [heq, LieSubalgebra.mem_map]; exact ⟨x, hx, rfl⟩
    have hcomm : ⁅phi4Mat 0 e1, conjO P hP x⁆ = 0 := by
      rw [mem_canonO4_0_iff] at hPx
      obtain ⟨u, c, hux⟩ := hPx
      rw [hux, phi4Mat_lie, cross_zero_left, cross_smul_right, cross_self, smul_zero, phi4Mat_zero]
    have hlie : conjO P hP ⁅B, x⁆ = 0 := by
      rw [(conjO P hP).map_lie, hPB]; exact hcomm
    exact (conjO P hP).injective (by simp only [LieEquiv.coe_toLieHom]; rw [hlie, map_zero])
  rw [mem_canonO4_1_iff] at hB1
  obtain ⟨u, c, rfl⟩ := hB1
  have hu0 : u = 0 := by
    have h1 := hBcent (phi4Mat e1 0) ((mem_canonO4_1_iff _).mpr ⟨e1, 0, by simp⟩)
    have h2 := hBcent (phi4Mat e2 0) ((mem_canonO4_1_iff _).mpr ⟨e2, 0, by simp⟩)
    have h1' := congr_arg (fun A => (phi4Inv A).1) h1
    have h2' := congr_arg (fun A => (phi4Inv A).1) h2
    rw [phi4Mat_lie, phi4Inv_phi4Mat] at h1' h2'
    have hinv0 : (phi4Inv 0).1 = 0 := by ext i; fin_cases i <;> simp [phi4Inv]
    rw [hinv0] at h1' h2'
    ext i; fin_cases i
    · have := congr_fun h2' 2; simpa [cross, e2] using this
    · have := congr_fun h1' 2; simpa [cross, e1] using this
    · have := congr_fun h1' 1; simpa [cross, e1] using this
  subst hu0
  -- Now (phi4Mat 0 (c • nv)).val ^ 2 = 0, so (phi4Mat 0 e1).val ^ 2 = 0, contradiction!
  have hBsq : (phi4Mat 0 (c • nv)).val * (phi4Mat 0 (c • nv)).val = 0 := by
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phi4Mat, nv, Matrix.mul_apply, Fin.sum_univ_four] <;>
      (try ring) <;> (rw [hi]; ring)
  have hAsq : (phi4Mat 0 e1).val * (phi4Mat 0 e1).val = 0 := by
    have hPBv : P * (phi4Mat 0 (c • nv)).val * Pᵀ = (phi4Mat 0 e1).val := congr_arg OMat.val hPB
    calc
      (phi4Mat 0 e1).val * (phi4Mat 0 e1).val
          = (P * (phi4Mat 0 (c • nv)).val * Pᵀ) * (P * (phi4Mat 0 (c • nv)).val * Pᵀ) := by
            rw [hPBv]
      _ = P * ((phi4Mat 0 (c • nv)).val * (phi4Mat 0 (c • nv)).val) * Pᵀ := by
            have : P * (phi4Mat 0 (c • nv)).val * Pᵀ * (P * (phi4Mat 0 (c • nv)).val * Pᵀ) =
                P * (phi4Mat 0 (c • nv)).val * (Pᵀ * P) * (phi4Mat 0 (c • nv)).val * Pᵀ := by
              simp [Matrix.mul_assoc]
            rw [this, hP, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hBsq, Matrix.mul_zero, Matrix.zero_mul]
  have h00 := congr_fun (congr_fun hAsq 0) 0
  simp [phi4Mat, e1, Matrix.mul_apply, Fin.sum_univ_four] at h00

lemma canonO4_unique {i j : Fin 3} {P Q : Matrix (Fin 4) (Fin 4) ℂ}
    (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    (heq : (canonO4 i).map (conjO P hP).toLieHom = (canonO4 j).map (conjO Q hQ).toLieHom) :
    i = j := by
  have hP' : Pᵀᵀ * Pᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hP
  set R := Pᵀ * Q
  have hR : Rᵀ * R = 1 := orth_mul hP' hQ
  have hred : canonO4 i = (canonO4 j).map (conjO R hR).toLieHom := by
    ext x
    constructor
    · intro hx
      have hPx : conjO P hP x ∈ (canonO4 j).map (conjO Q hQ).toLieHom := by
        rw [← heq, LieSubalgebra.mem_map]; exact ⟨x, hx, rfl⟩
      simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom] at hPx ⊢
      obtain ⟨y, hy, hQy⟩ := hPx
      refine ⟨y, hy, ?_⟩
      change conjO (Pᵀ * Q) hR y = x
      rw [conjO_mul hP' hQ, hQy, ← conjO_symm_eq hP]
      exact (conjO P hP).symm_apply_apply x
    · intro hx
      rw [LieSubalgebra.mem_map] at hx
      obtain ⟨y, hy, hRy⟩ := hx
      have hQy : conjO Q hQ y ∈ (canonO4 i).map (conjO P hP).toLieHom := by
        rw [heq, LieSubalgebra.mem_map]; exact ⟨y, hy, rfl⟩
      simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom] at hQy
      obtain ⟨z, hz, hPz⟩ := hQy
      have hxz : x = z := by
        rw [← hRy]
        change conjO (Pᵀ * Q) hR y = z
        rw [conjO_mul hP' hQ, ← hPz, ← conjO_symm_eq hP]
        exact (conjO P hP).symm_apply_apply z
      rwa [hxz]
  have hsolv_iff : ∀ k l : Fin 3, ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : Mᵀ * M = 1),
      canonO4 k = (canonO4 l).map (conjO M hM).toLieHom →
      ((∀ x ∈ canonO4 k, ∀ y ∈ canonO4 k, ∀ z ∈ canonO4 k, ∀ w ∈ canonO4 k, ⁅⁅x, y⁆, ⁅z, w⁆⁆ = 0) ↔
       (∀ x ∈ canonO4 l, ∀ y ∈ canonO4 l, ∀ z ∈ canonO4 l, ∀ w ∈ canonO4 l, ⁅⁅x, y⁆, ⁅z, w⁆⁆ = 0)) := by
    intro k l M hM hkl
    constructor
    · intro hk x hx y hy z hz w hw
      have h1 := hk _ (by rw [hkl, LieSubalgebra.mem_map]; exact ⟨x, hx, rfl⟩)
                    _ (by rw [hkl, LieSubalgebra.mem_map]; exact ⟨y, hy, rfl⟩)
                    _ (by rw [hkl, LieSubalgebra.mem_map]; exact ⟨z, hz, rfl⟩)
                    _ (by rw [hkl, LieSubalgebra.mem_map]; exact ⟨w, hw, rfl⟩)
      simp only [LieEquiv.coe_toLieHom] at h1
      rw [← (conjO M hM).map_lie, ← (conjO M hM).map_lie, ← (conjO M hM).map_lie] at h1
      exact (conjO M hM).injective (by simp only [LieEquiv.coe_toLieHom]; rw [h1, map_zero])
    · intro hl x hx y hy z hz w hw
      rw [hkl, LieSubalgebra.mem_map] at hx hy hz hw
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      obtain ⟨z', hz', rfl⟩ := hz
      obtain ⟨w', hw', rfl⟩ := hw
      simp only [LieEquiv.coe_toLieHom]
      rw [← (conjO M hM).map_lie, ← (conjO M hM).map_lie, ← (conjO M hM).map_lie,
        hl x' hx' y' hy' z' hz' w' hw', map_zero]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hred heq
  · rfl
  · exact absurd hred (canonO4_0_ne_1 hR)
  · exact absurd ((hsolv_iff 0 2 R hR hred).mpr canonO4_2_solvable) canonO4_0_not_solvable
  · have hR' : Rᵀᵀ * Rᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hR
    have hred' : canonO4 0 = (canonO4 1).map (conjO Rᵀ hR').toLieHom := by
      ext x; constructor
      · intro hx; simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
        refine ⟨conjO R hR x, by rw [hred, LieSubalgebra.mem_map]; exact ⟨x, hx, rfl⟩, ?_⟩
        rw [← conjO_symm_eq hR]; exact (conjO R hR).symm_apply_apply x
      · intro hx; simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [hred] at hy
        simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        have : conjO Rᵀ hR' (conjO R hR z) = z := by
          rw [← conjO_symm_eq hR]; exact (conjO R hR).symm_apply_apply z
        rwa [this]
    exact absurd hred' (canonO4_0_ne_1 hR')
  · rfl
  · exact absurd ((hsolv_iff 1 2 R hR hred).mpr canonO4_2_solvable) canonO4_1_not_solvable
  · exact absurd ((hsolv_iff 2 0 R hR hred).mp canonO4_2_solvable) canonO4_0_not_solvable
  · exact absurd ((hsolv_iff 2 1 R hR hred).mp canonO4_2_solvable) canonO4_1_not_solvable
  · rfl

-- Now non-conjugacy for canonEuc
def toOLin : EucLie →ₗ[ℂ] o 3 where
  toFun x := x.toO
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma mem_canonEuc_0_toO {x : EucLie} (hx : x ∈ canonEuc 0) :
    ∃ c : ℂ, x.toO = c • hatMat e1 := by
  change x ∈ (canonEuc 0).toSubmodule at hx
  rw [canonEuc_0_toSubmodule] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨c1, hc1⟩ := ihy; obtain ⟨c2, hc2⟩ := ihz
    exact ⟨c1 + c2, by simp [hc1, hc2, add_smul]⟩
  | smul r y _ ihy =>
    obtain ⟨c, hc⟩ := ihy
    exact ⟨r * c, by simp [hc, mul_smul]⟩

lemma mem_canonEuc_1_toO {x : EucLie} (hx : x ∈ canonEuc 1) :
    ∃ c : ℂ, x.toO = c • hatMat nv := by
  change x ∈ (canonEuc 1).toSubmodule at hx
  rw [canonEuc_1_toSubmodule] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨c1, hc1⟩ := ihy; obtain ⟨c2, hc2⟩ := ihz
    exact ⟨c1 + c2, by simp [hc1, hc2, add_smul]⟩
  | smul r y _ ihy =>
    obtain ⟨c, hc⟩ := ihy
    exact ⟨r * c, by simp [hc, mul_smul]⟩

lemma finrank_toO_canonEuc_0 :
    Module.finrank ℂ ((canonEuc 0).toSubmodule.map toOLin) = 1 := by
  have heq : (canonEuc 0).toSubmodule.map toOLin = Submodule.span ℂ {hatMat e1} := by
    apply le_antisymm
    · rintro A ⟨x, hx, rfl⟩
      obtain ⟨c, hc⟩ := mem_canonEuc_0_toO hx
      change x.toO ∈ _
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro A rfl
      refine ⟨⟨hatMat e1, 0⟩, ?_, rfl⟩
      change _ ∈ (canonEuc 0).toSubmodule
      rw [canonEuc_0_toSubmodule]
      exact Submodule.subset_span (by simp)
  rw [heq]
  have hne : hatMat e1 ≠ 0 := by
    intro h; have := congr_fun (congr_fun (congr_arg OMat.val h) 2) 1; simp [hatMat, e1] at this
  exact finrank_span_singleton hne

lemma finrank_toO_canonEuc_1 :
    Module.finrank ℂ ((canonEuc 1).toSubmodule.map toOLin) = 1 := by
  have heq : (canonEuc 1).toSubmodule.map toOLin = Submodule.span ℂ {hatMat nv} := by
    apply le_antisymm
    · rintro A ⟨x, hx, rfl⟩
      obtain ⟨c, hc⟩ := mem_canonEuc_1_toO hx
      change x.toO ∈ _
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro A rfl
      refine ⟨⟨hatMat nv, 0⟩, ?_, rfl⟩
      change _ ∈ (canonEuc 1).toSubmodule
      rw [canonEuc_1_toSubmodule]
      exact Submodule.subset_span (by simp)
  rw [heq]
  have hne : hatMat nv ≠ 0 := by
    intro h; have := congr_fun (congr_fun (congr_arg OMat.val h) 0) 2; simp [hatMat, nv] at this
  exact finrank_span_singleton hne

lemma finrank_toO_canonEuc_2 :
    Module.finrank ℂ ((canonEuc 2).toSubmodule.map toOLin) = 2 := by
  have heq : (canonEuc 2).toSubmodule.map toOLin = Submodule.span ℂ {hatMat hv, hatMat nv} := by
    apply le_antisymm
    · rintro A ⟨x, hx, rfl⟩
      change x ∈ (canonEuc 2).toSubmodule at hx
      rw [canonEuc_2_toSubmodule] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl | rfl
        · exact Submodule.subset_span (by simp [toOLin])
        · exact Submodule.subset_span (by simp [toOLin])
        · exact zero_mem _
        · exact zero_mem _
      | zero => exact zero_mem _
      | add y z _ _ ihy ihz => exact Submodule.add_mem _ ihy ihz
      | smul r y _ ihy => exact Submodule.smul_mem _ r ihy
    · rw [Submodule.span_le]
      rintro A (rfl | rfl)
      · refine ⟨⟨hatMat hv, 0⟩, ?_, rfl⟩
        change _ ∈ (canonEuc 2).toSubmodule; rw [canonEuc_2_toSubmodule]
        exact Submodule.subset_span (by simp)
      · refine ⟨⟨hatMat nv, 0⟩, ?_, rfl⟩
        change _ ∈ (canonEuc 2).toSubmodule; rw [canonEuc_2_toSubmodule]
        exact Submodule.subset_span (by simp)
  rw [heq]
  have hli : LinearIndependent ℂ ![hatMat hv, hatMat nv] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • hv + g 1 • nv = 0 := by
      have h1 : g 0 • hatMat hv + g 1 • hatMat nv = 0 := by
        simpa [Fin.sum_univ_two] using hg
      have h2 := congr_arg hatEquiv.symm h1
      simp only [map_add, map_smul, map_zero] at h2
      simpa [hatEquiv, unhat_hatMat] using h2
    intro k; fin_cases k
    · have := congr_fun hg' 0; simp [hv, nv] at this; exact this
    · have := congr_fun hg' 1; simp [hv, nv] at this; exact this
  have hrange : Set.range ![hatMat hv, hatMat nv] = {hatMat hv, hatMat nv} := by
    ext z; simp [Fin.exists_fin_two]; tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

lemma trace_conjO_sq {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : Pᵀ * P = 1) (A : o n) :
    Matrix.trace ((conjO P hP A).val * (conjO P hP A).val) = Matrix.trace (A.val * A.val) := by
  have h1 : (P * A.val * Pᵀ) * (P * A.val * Pᵀ) = P * (A.val * A.val) * Pᵀ := by
    calc
      P * A.val * Pᵀ * (P * A.val * Pᵀ)
          = P * A.val * (Pᵀ * P) * A.val * Pᵀ := by simp [Matrix.mul_assoc]
      _ = P * (A.val * A.val) * Pᵀ := by rw [hP, Matrix.mul_one]; simp [Matrix.mul_assoc]
  rw [conjO_val, h1, Matrix.trace_mul_cycle, hP, Matrix.one_mul]

lemma canonEuc_unique {i j : Fin 3} {P Q : Matrix (Fin 3) (Fin 3) ℂ}
    (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) (c d : Fin 3 → ℂ)
    (heq : (canonEuc i).map (conjEuc P hP c).toLieHom =
      (canonEuc j).map (conjEuc Q hQ d).toLieHom) :
    i = j := by
  -- First compare finrank of toO projection
  have hmap_toO : ∀ (H : LieSubalgebra ℂ EucLie) (M : Matrix (Fin 3) (Fin 3) ℂ)
      (hM : Mᵀ * M = 1) (v : Fin 3 → ℂ),
      Module.finrank ℂ ((H.map (conjEuc M hM v).toLieHom).toSubmodule.map toOLin) =
        Module.finrank ℂ (H.toSubmodule.map toOLin) := by
    intro H M hM v
    have hsub : (H.map (conjEuc M hM v).toLieHom).toSubmodule.map toOLin =
        (H.toSubmodule.map toOLin).map (conjO M hM).toLinearEquiv.toLinearMap := by
      ext A
      simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
      constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y.toO, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨B, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨conjEuc M hM v y, ⟨y, hy, rfl⟩, rfl⟩
    rw [hsub]
    exact LinearEquiv.finrank_map_eq (conjO M hM).toLinearEquiv _
  have hfin : Module.finrank ℂ ((canonEuc i).toSubmodule.map toOLin) =
      Module.finrank ℂ ((canonEuc j).toSubmodule.map toOLin) := by
    rw [← hmap_toO (canonEuc i) P hP c, heq, hmap_toO (canonEuc j) Q hQ d]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hfin heq
  · rfl
  · exfalso
    have hx0 : (⟨hatMat e1, 0⟩ : EucLie) ∈ canonEuc 0 := by
      change _ ∈ (canonEuc 0).toSubmodule; rw [canonEuc_0_toSubmodule]
      exact Submodule.subset_span (by simp)
    have hPx : conjEuc P hP c ⟨hatMat e1, 0⟩ ∈ (canonEuc 1).map (conjEuc Q hQ d).toLieHom := by
      rw [← heq, LieSubalgebra.mem_map]; exact ⟨_, hx0, rfl⟩
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom] at hPx
    obtain ⟨y, hy1, hQy⟩ := hPx
    obtain ⟨r, hr⟩ := mem_canonEuc_1_toO hy1
    have htoO : conjO Q hQ y.toO = conjO P hP (hatMat e1) := congr_arg EucLie.toO hQy
    have htr := congr_arg (fun A : o 3 => Matrix.trace (A.val * A.val)) htoO
    rw [trace_conjO_sq Q hQ, trace_conjO_sq P hP, hr, ← hatMat_smul,
      trace_hatMat_sq, trace_hatMat_sq] at htr
    simp [dot3, e1, nv] at htr
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have : (1 : ℂ) = 0 := by linear_combination -htr + r * r * hi
    norm_num at this
  · rw [finrank_toO_canonEuc_0, finrank_toO_canonEuc_2] at hfin; omega
  · exfalso
    have hx0 : (⟨hatMat e1, 0⟩ : EucLie) ∈ canonEuc 0 := by
      change _ ∈ (canonEuc 0).toSubmodule; rw [canonEuc_0_toSubmodule]
      exact Submodule.subset_span (by simp)
    have hQx : conjEuc Q hQ d ⟨hatMat e1, 0⟩ ∈ (canonEuc 1).map (conjEuc P hP c).toLieHom := by
      rw [heq, LieSubalgebra.mem_map]; exact ⟨_, hx0, rfl⟩
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom] at hQx
    obtain ⟨y, hy1, hPy⟩ := hQx
    obtain ⟨r, hr⟩ := mem_canonEuc_1_toO hy1
    have htoO : conjO P hP y.toO = conjO Q hQ (hatMat e1) := congr_arg EucLie.toO hPy
    have htr := congr_arg (fun A : o 3 => Matrix.trace (A.val * A.val)) htoO
    rw [trace_conjO_sq P hP, trace_conjO_sq Q hQ, hr, ← hatMat_smul,
      trace_hatMat_sq, trace_hatMat_sq] at htr
    simp [dot3, e1, nv] at htr
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have : (1 : ℂ) = 0 := by linear_combination -htr + r * r * hi
    norm_num at this
  · rfl
  · rw [finrank_toO_canonEuc_1, finrank_toO_canonEuc_2] at hfin; omega
  · rw [finrank_toO_canonEuc_2, finrank_toO_canonEuc_0] at hfin; omega
  · rw [finrank_toO_canonEuc_2, finrank_toO_canonEuc_1] at hfin; omega
  · rfl

-- ============================================================================
-- Section 7: Classification of 4D subalgebras of o(4, C)
-- ============================================================================

noncomputable def pi1O4 : o 4 →ₗ[ℂ] (Fin 3 → ℂ) :=
  (LinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).comp phi4Equiv.symm.toLinearMap

noncomputable def pi2O4 : o 4 →ₗ[ℂ] (Fin 3 → ℂ) :=
  (LinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).comp phi4Equiv.symm.toLinearMap

lemma pi1O4_phi4Mat (u v : Fin 3 → ℂ) : pi1O4 (phi4Mat u v) = u := by
  simp [pi1O4, phi4Equiv, phi4Inv_phi4Mat]

lemma pi2O4_phi4Mat (u v : Fin 3 → ℂ) : pi2O4 (phi4Mat u v) = v := by
  simp [pi2O4, phi4Equiv, phi4Inv_phi4Mat]

lemma pi1O4_lie (A B : o 4) : pi1O4 ⁅A, B⁆ = cross (pi1O4 A) (pi1O4 B) := by
  rw [← phi4Mat_phi4Inv A, ← phi4Mat_phi4Inv B, phi4Mat_lie,
    pi1O4_phi4Mat, pi1O4_phi4Mat, pi1O4_phi4Mat]

lemma pi2O4_lie (A B : o 4) : pi2O4 ⁅A, B⁆ = cross (pi2O4 A) (pi2O4 B) := by
  rw [← phi4Mat_phi4Inv A, ← phi4Mat_phi4Inv B, phi4Mat_lie,
    pi2O4_phi4Mat, pi2O4_phi4Mat, pi2O4_phi4Mat]

lemma classify_o4_31 (H : LieSubalgebra ℂ (o 4)) (hH : Module.finrank ℂ H = 4)
    (hK1 : Module.finrank ℂ (H.toSubmodule.map pi1O4) = 3)
    (hK2 : Module.finrank ℂ (H.toSubmodule.map pi2O4) = 1) :
    ∃ (i : Fin 3) (P : Matrix (Fin 4) (Fin 4) ℂ) (hP : Pᵀ * P = 1),
      H = (canonO4 i).map (conjO P hP).toLieHom := by
  -- K2 is 1-dimensional, spanned by some v ≠ 0
  set K2 := H.toSubmodule.map pi2O4
  let bK2 := Module.finBasisOfFinrankEq ℂ K2 hK2
  set v : Fin 3 → ℂ := (bK2 0).val
  have hvK2 : v ∈ K2 := (bK2 0).property
  have hv_ne : v ≠ 0 := by
    intro h0; exact bK2.ne_zero 0 (Subtype.ext h0)
  have hK2_span : ∀ w ∈ K2, ∃ c : ℂ, w = c • v := fun w hw => by
    refine ⟨bK2.repr ⟨w, hw⟩ 0, ?_⟩
    have := (bK2.sum_repr ⟨w, hw⟩).symm
    simpa [Fin.sum_univ_one, v] using congr_arg Subtype.val this
  by_cases hvv : dot3 v v = 0
  · obtain ⟨a, b, c, d, hq, lam, hlam, hqnv⟩ := exists_qAd_nv v hv_ne hvv
    set P := qR a (-b) (-c) (-d)
    have hP : Pᵀ * P = 1 := qR_orth (by linear_combination hq)
    refine ⟨1, P, hP, ?_⟩
    have hle : H.toSubmodule ≤ ((canonO4 1).map (conjO P hP).toLieHom).toSubmodule := by
      intro A hA
      have hvA : pi2O4 A ∈ K2 := ⟨A, hA, rfl⟩
      obtain ⟨t, ht⟩ := hK2_span _ hvA
      have hA_eq : A = phi4Mat (pi1O4 A) (t • v) := by
        rw [← ht]
        exact (phi4Mat_phi4Inv A).symm
      rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
      refine ⟨phi4Mat (pi1O4 A) ((t / lam) • nv), (mem_canonO4_1_iff _).mpr ⟨pi1O4 A, t / lam, rfl⟩, ?_⟩
      change conjO (qR a (-b) (-c) (-d)) _ (phi4Mat (pi1O4 A) ((t / lam) • nv)) = A
      rw [conjO_qR_conj hq, Matrix.mulVec_smul, hqnv, smul_smul, div_mul_cancel₀ _ hlam, ← hA_eq]
    have hfin_eq : Module.finrank ℂ H.toSubmodule =
        Module.finrank ℂ ((canonO4 1).map (conjO P hP).toLieHom).toSubmodule := by
      change Module.finrank ℂ H = Module.finrank ℂ ((canonO4 1).map (conjO P hP).toLieHom)
      rw [hH, finrank_lieMap, finrank_canonO4]
    exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle hfin_eq)
  · obtain ⟨r, hr⟩ := exists_sqrt (dot3 v v)
    have hr0 : r ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hr; exact hvv hr.symm
    set v' := r⁻¹ • v
    have hv' : dot3 v' v' = 1 := by
      simp only [v', dot3_smul_left, dot3_smul_right, ← hr]
      field_simp [hr0]
    obtain ⟨a, b, c, d, hq, hqe1⟩ := exists_qAd_e1 v' hv'
    set P := qR a (-b) (-c) (-d)
    have hP : Pᵀ * P = 1 := qR_orth (by linear_combination hq)
    refine ⟨0, P, hP, ?_⟩
    have hle : H.toSubmodule ≤ ((canonO4 0).map (conjO P hP).toLieHom).toSubmodule := by
      intro A hA
      have hvA : pi2O4 A ∈ K2 := ⟨A, hA, rfl⟩
      obtain ⟨t, ht⟩ := hK2_span _ hvA
      have hA_eq : A = phi4Mat (pi1O4 A) (t • v) := by
        rw [← ht]
        exact (phi4Mat_phi4Inv A).symm
      rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
      refine ⟨phi4Mat (pi1O4 A) ((t * r) • e1), (mem_canonO4_0_iff _).mpr ⟨pi1O4 A, t * r, rfl⟩, ?_⟩
      change conjO (qR a (-b) (-c) (-d)) _ (phi4Mat (pi1O4 A) ((t * r) • e1)) = A
      rw [conjO_qR_conj hq, Matrix.mulVec_smul, hqe1]
      simp only [v', smul_smul]
      have : t * r * r⁻¹ = t := by field_simp [hr0]
      rw [this, ← hA_eq]
    have hfin_eq : Module.finrank ℂ H.toSubmodule =
        Module.finrank ℂ ((canonO4 0).map (conjO P hP).toLieHom).toSubmodule := by
      change Module.finrank ℂ H = Module.finrank ℂ ((canonO4 0).map (conjO P hP).toLieHom)
      rw [hH, finrank_lieMap, finrank_canonO4]
    exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle hfin_eq)

lemma classify_o4 (H : LieSubalgebra ℂ (o 4)) (hH : Module.finrank ℂ H = 4) :
    ∃ (i : Fin 3) (P : Matrix (Fin 4) (Fin 4) ℂ) (hP : Pᵀ * P = 1),
      H = (canonO4 i).map (conjO P hP).toLieHom := by
  set K1 := H.toSubmodule.map pi1O4
  set K2 := H.toSubmodule.map pi2O4
  have hK1_le : Module.finrank ℂ K1 ≤ 3 := by
    have := Submodule.finrank_le K1
    simpa [Module.finrank_fin_fun] using this
  have hK2_le : Module.finrank ℂ K2 ≤ 3 := by
    have := Submodule.finrank_le K2
    simpa [Module.finrank_fin_fun] using this
  -- Rank-nullity for pi1O4 and pi2O4 restricted to H
  let f1 : H.toSubmodule →ₗ[ℂ] (Fin 3 → ℂ) := pi1O4.comp H.toSubmodule.subtype
  let f2 : H.toSubmodule →ₗ[ℂ] (Fin 3 → ℂ) := pi2O4.comp H.toSubmodule.subtype
  have hr1 : LinearMap.range f1 = K1 := by
    ext u; simp [f1, K1]
  have hr2 : LinearMap.range f2 = K2 := by
    ext u; simp [f2, K2]
  have hrn1 : Module.finrank ℂ K1 + Module.finrank ℂ (LinearMap.ker f1) = 4 := by
    rw [← hr1, LinearMap.finrank_range_add_finrank_ker f1]
    exact hH
  have hrn2 : Module.finrank ℂ K2 + Module.finrank ℂ (LinearMap.ker f2) = 4 := by
    rw [← hr2, LinearMap.finrank_range_add_finrank_ker f2]
    exact hH
  -- N1 = pi2O4 (ker f1) is a subspace of K2 of dimension finrank (ker f1)
  set N1 : Submodule ℂ (Fin 3 → ℂ) := (LinearMap.ker f1).map f2
  set N2 : Submodule ℂ (Fin 3 → ℂ) := (LinearMap.ker f2).map f1
  have hN1_fin : Module.finrank ℂ N1 = Module.finrank ℂ (LinearMap.ker f1) := by
    let g := f2.comp (LinearMap.ker f1).subtype
    have hker : LinearMap.ker g = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨⟨A, hA⟩, hA1⟩ hA2
      apply Subtype.ext; apply Subtype.ext
      change A = 0
      have h1 : pi1O4 A = 0 := hA1
      have h2 : pi2O4 A = 0 := hA2
      calc A = phi4Mat (pi1O4 A) (pi2O4 A) := (phi4Mat_phi4Inv A).symm
        _ = phi4Mat 0 0 := by rw [h1, h2]
        _ = 0 := phi4Mat_zero
    have hrange : LinearMap.range g = N1 := by
      ext u; simp [g, N1]
    have h := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange, hker, finrank_bot, add_zero] at h
    exact h
  have hN2_fin : Module.finrank ℂ N2 = Module.finrank ℂ (LinearMap.ker f2) := by
    let g := f1.comp (LinearMap.ker f2).subtype
    have hker : LinearMap.ker g = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨⟨A, hA⟩, hA2⟩ hA1
      apply Subtype.ext; apply Subtype.ext
      change A = 0
      have h1 : pi1O4 A = 0 := hA1
      have h2 : pi2O4 A = 0 := hA2
      calc A = phi4Mat (pi1O4 A) (pi2O4 A) := (phi4Mat_phi4Inv A).symm
        _ = phi4Mat 0 0 := by rw [h1, h2]
        _ = 0 := phi4Mat_zero
    have hrange : LinearMap.range g = N2 := by
      ext u; simp [g, N2]
    have h := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange, hker, finrank_bot, add_zero] at h
    exact h
  have hN1_le : N1 ≤ K2 := by
    rintro v ⟨⟨A, hA⟩, _, rfl⟩; exact ⟨A, hA, rfl⟩
  have hN2_le : N2 ≤ K1 := by
    rintro u ⟨⟨A, hA⟩, _, rfl⟩; exact ⟨A, hA, rfl⟩
  have hN1_le_fin : Module.finrank ℂ N1 ≤ Module.finrank ℂ K2 := Submodule.finrank_mono hN1_le
  have hN2_le_fin : Module.finrank ℂ N2 ≤ Module.finrank ℂ K1 := Submodule.finrank_mono hN2_le
  have hN2_ideal : ∀ u ∈ K1, ∀ w ∈ N2, cross u w ∈ N2 := by
    rintro u ⟨A, hA, rfl⟩ w ⟨⟨B, hB⟩, hB2, rfl⟩
    refine ⟨⟨⁅A, B⁆, H.lie_mem hA hB⟩, ?_, ?_⟩
    · change pi2O4 ⁅A, B⁆ = 0
      have hB2' : pi2O4 B = 0 := hB2
      rw [pi2O4_lie, hB2']
      ext i; fin_cases i <;> simp [cross]
    · change pi1O4 ⁅A, B⁆ = cross (pi1O4 A) (pi1O4 B)
      exact pi1O4_lie A B
  have hN1_ideal : ∀ u ∈ K2, ∀ w ∈ N1, cross u w ∈ N1 := by
    rintro u ⟨A, hA, rfl⟩ w ⟨⟨B, hB⟩, hB1, rfl⟩
    refine ⟨⟨⁅A, B⁆, H.lie_mem hA hB⟩, ?_, ?_⟩
    · change pi1O4 ⁅A, B⁆ = 0
      have hB1' : pi1O4 B = 0 := hB1
      rw [pi1O4_lie, hB1']
      ext i; fin_cases i <;> simp [cross]
    · change pi2O4 ⁅A, B⁆ = cross (pi2O4 A) (pi2O4 B)
      exact pi2O4_lie A B
  -- Case split on (finrank K1, finrank K2)
  have hcases : (Module.finrank ℂ K1 = 3 ∧ Module.finrank ℂ K2 = 1) ∨
      (Module.finrank ℂ K1 = 1 ∧ Module.finrank ℂ K2 = 3) ∨
      (Module.finrank ℂ K1 = 2 ∧ Module.finrank ℂ K2 = 2) := by
    have hK1_ge : Module.finrank ℂ K1 + Module.finrank ℂ K2 ≥ 4 := by omega
    by_cases h13 : Module.finrank ℂ K1 = 3
    · have hK1_top : K1 = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [h13, Module.finrank_fin_fun])
      by_cases h21 : Module.finrank ℂ K2 = 1
      · exact Or.inl ⟨h13, h21⟩
      · by_cases h22 : Module.finrank ℂ K2 = 2
        · exfalso
          exact no_2d_ideal N2 (by omega) (fun u v hv => hN2_ideal u (by rw [hK1_top]; trivial) v hv)
        · have h23 : Module.finrank ℂ K2 = 3 := by omega
          exfalso
          exact no_1d_ideal N2 (by omega) (fun u v hv => hN2_ideal u (by rw [hK1_top]; trivial) v hv)
    · by_cases h12 : Module.finrank ℂ K1 = 2
      · by_cases h22 : Module.finrank ℂ K2 = 2
        · exact Or.inr (Or.inr ⟨h12, h22⟩)
        · have h23 : Module.finrank ℂ K2 = 3 := by omega
          have hK2_top : K2 = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [h23, Module.finrank_fin_fun])
          exfalso
          exact no_2d_ideal N1 (by omega) (fun u v hv => hN1_ideal u (by rw [hK2_top]; trivial) v hv)
      · have h11 : Module.finrank ℂ K1 = 1 := by omega
        have h23 : Module.finrank ℂ K2 = 3 := by omega
        exact Or.inr (Or.inl ⟨h11, h23⟩)
  rcases hcases with ⟨h13, h21⟩ | ⟨h11, h23⟩ | ⟨h12, h22⟩
  · exact classify_o4_31 H hH h13 h21
  · -- Swap factors using swapMat
    set H' := H.map (conjO swapMat swapMat_orth).toLieHom
    have hH' : Module.finrank ℂ H' = 4 := by rw [finrank_lieMap, hH]
    have hK1' : H'.toSubmodule.map pi1O4 = K2 := by
      ext u
      simp only [H', K2, Submodule.mem_map, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map,
        LieEquiv.coe_toLieHom]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        refine ⟨A, hA, ?_⟩
        rw [← phi4Mat_phi4Inv A, conjO_swap, pi1O4_phi4Mat, pi2O4_phi4Mat]
      · rintro ⟨A, hA, rfl⟩
        refine ⟨conjO swapMat swapMat_orth A, ⟨A, hA, rfl⟩, ?_⟩
        rw [← phi4Mat_phi4Inv A, conjO_swap, pi1O4_phi4Mat, pi2O4_phi4Mat]
    have hK2' : H'.toSubmodule.map pi2O4 = K1 := by
      ext u
      simp only [H', K1, Submodule.mem_map, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map,
        LieEquiv.coe_toLieHom]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        refine ⟨A, hA, ?_⟩
        rw [← phi4Mat_phi4Inv A, conjO_swap, pi1O4_phi4Mat, pi2O4_phi4Mat]
      · rintro ⟨A, hA, rfl⟩
        refine ⟨conjO swapMat swapMat_orth A, ⟨A, hA, rfl⟩, ?_⟩
        rw [← phi4Mat_phi4Inv A, conjO_swap, pi1O4_phi4Mat, pi2O4_phi4Mat]
    obtain ⟨i, P, hP, hH'eq⟩ := classify_o4_31 H' hH' (by rw [hK1']; exact h23) (by rw [hK2']; exact h11)
    have hS2 : swapMat * swapMat = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [swapMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
    have hSt : swapMatᵀ = swapMat := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [swapMat]
    have hSinv : ∀ X : o 4, conjO swapMat swapMat_orth (conjO swapMat swapMat_orth X) = X := by
      intro X; apply omat_ext; simp only [conjO_val, hSt]
      calc swapMat * (swapMat * X.val * swapMat) * swapMat
          = (swapMat * swapMat) * X.val * (swapMat * swapMat) := by simp [Matrix.mul_assoc]
        _ = X.val := by rw [hS2, Matrix.one_mul, Matrix.mul_one]
    refine ⟨i, swapMat * P, orth_mul swapMat_orth hP, ?_⟩
    ext A
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
    constructor
    · intro hA
      have hSA : conjO swapMat swapMat_orth A ∈ H' := by
        rw [LieSubalgebra.mem_map]; exact ⟨A, hA, rfl⟩
      rw [hH'eq, LieSubalgebra.mem_map] at hSA
      obtain ⟨B, hB, hPB⟩ := hSA
      refine ⟨B, hB, ?_⟩
      change conjO (swapMat * P) _ B = A
      rw [conjO_mul swapMat_orth hP, show conjO P hP B = conjO swapMat swapMat_orth A from hPB, hSinv]
    · rintro ⟨B, hB, rfl⟩
      have hPB : conjO P hP B ∈ H' := by
        rw [hH'eq, LieSubalgebra.mem_map]; exact ⟨B, hB, rfl⟩
      rw [LieSubalgebra.mem_map] at hPB
      obtain ⟨C, hC, hSC⟩ := hPB
      have heq : conjO (swapMat * P) (orth_mul swapMat_orth hP) B = C := by
        rw [conjO_mul swapMat_orth hP, show conjO P hP B = conjO swapMat swapMat_orth C from hSC.symm, hSinv]
      rwa [heq]
  · -- Case (2, 2): K1 and K2 are 2D subalgebras (Borels)
    have hK1_cross : ∀ u ∈ K1, ∀ v ∈ K1, cross u v ∈ K1 := by
      rintro u ⟨A, hA, rfl⟩ v ⟨B, hB, rfl⟩
      exact ⟨⁅A, B⁆, H.lie_mem hA hB, pi1O4_lie A B⟩
    have hK2_cross : ∀ u ∈ K2, ∀ v ∈ K2, cross u v ∈ K2 := by
      rintro u ⟨A, hA, rfl⟩ v ⟨B, hB, rfl⟩
      exact ⟨⁅A, B⁆, H.lie_mem hA hB, pi2O4_lie A B⟩
    obtain ⟨a1, b1, c1, d1, hq1, hK1_eq⟩ := exists_qAd_borel K1 h12 hK1_cross
    obtain ⟨a2, b2, c2, d2, hq2, hK2_eq⟩ := exists_qAd_borel K2 h22 hK2_cross
    set P1 := qL a1 b1 c1 d1
    set P2 := qR a2 (-b2) (-c2) (-d2)
    have hP1 : P1ᵀ * P1 = 1 := qL_orth hq1
    have hP2 : P2ᵀ * P2 = 1 := qR_orth (by linear_combination hq2)
    refine ⟨2, P1 * P2, orth_mul hP1 hP2, ?_⟩
    have hle : H.toSubmodule ≤ ((canonO4 2).map (conjO (P1 * P2) (orth_mul hP1 hP2)).toLieHom).toSubmodule := by
      intro A hA
      have hu1 : pi1O4 A ∈ K1 := ⟨A, hA, rfl⟩
      have hu2 : pi2O4 A ∈ K2 := ⟨A, hA, rfl⟩
      rw [hK1_eq] at hu1; rw [hK2_eq] at hu2
      obtain ⟨x1, hx1, hx1eq⟩ := hu1
      obtain ⟨x2, hx2, hx2eq⟩ := hu2
      rw [SetLike.mem_coe, Submodule.mem_span_pair] at hx1 hx2
      obtain ⟨α1, β1, rfl⟩ := hx1
      obtain ⟨α2, β2, rfl⟩ := hx2
      rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
      refine ⟨phi4Mat (α1 • hv + β1 • nv) (α2 • hv + β2 • nv),
        (mem_canonO4_2_iff _).mpr ⟨α1, β1, α2, β2, rfl⟩, ?_⟩
      change conjO (P1 * P2) (orth_mul hP1 hP2) _ = A
      rw [conjO_mul hP1 hP2,
        show conjO P2 hP2 (phi4Mat (α1 • hv + β1 • nv) (α2 • hv + β2 • nv)) =
          phi4Mat (α1 • hv + β1 • nv) (qAd a2 b2 c2 d2 *ᵥ (α2 • hv + β2 • nv)) from conjO_qR_conj hq2 _ _,
        show conjO P1 hP1 (phi4Mat (α1 • hv + β1 • nv) (qAd a2 b2 c2 d2 *ᵥ (α2 • hv + β2 • nv))) =
          phi4Mat (qAd a1 b1 c1 d1 *ᵥ (α1 • hv + β1 • nv)) (qAd a2 b2 c2 d2 *ᵥ (α2 • hv + β2 • nv)) from conjO_qL hq1 _ _]
      have hx1' : qAd a1 b1 c1 d1 *ᵥ (α1 • hv + β1 • nv) = pi1O4 A := hx1eq
      have hx2' : qAd a2 b2 c2 d2 *ᵥ (α2 • hv + β2 • nv) = pi2O4 A := hx2eq
      rw [hx1', hx2']
      exact phi4Mat_phi4Inv A
    have hfin_eq : Module.finrank ℂ H.toSubmodule =
        Module.finrank ℂ ((canonO4 2).map (conjO (P1 * P2) (orth_mul hP1 hP2)).toLieHom).toSubmodule := by
      change Module.finrank ℂ H = Module.finrank ℂ ((canonO4 2).map (conjO (P1 * P2) (orth_mul hP1 hP2)).toLieHom)
      rw [hH, finrank_lieMap, finrank_canonO4]
    exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle hfin_eq)

-- ============================================================================
-- Section 8: Classification of 4D subalgebras of EucLie = o(3, C) ⋉ C^3
-- ============================================================================

def piO3 : EucLie →ₗ[ℂ] (Fin 3 → ℂ) :=
  (LinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).comp eucEquiv.symm.toLinearMap

def piVec : EucLie →ₗ[ℂ] (Fin 3 → ℂ) :=
  (LinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).comp eucEquiv.symm.toLinearMap

lemma piO3_apply (x : EucLie) : piO3 x = unhat x.toO := rfl
lemma piVec_apply (x : EucLie) : piVec x = x.vec := rfl

lemma piO3_lie (x y : EucLie) : piO3 ⁅x, y⁆ = cross (piO3 x) (piO3 y) := by
  simp only [piO3_apply, euclie_lie_toO]
  conv_lhs => rw [← hatMat_unhat x.toO, ← hatMat_unhat y.toO, hatMat_lie, unhat_hatMat]

lemma classify_euc (H : LieSubalgebra ℂ EucLie) (hH : Module.finrank ℂ H = 4) :
    ∃ (i : Fin 3) (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᵀ * P = 1) (c : Fin 3 → ℂ),
      H = (canonEuc i).map (conjEuc P hP c).toLieHom := by
  set K := H.toSubmodule.map piO3
  let fO : H.toSubmodule →ₗ[ℂ] (Fin 3 → ℂ) := piO3.comp H.toSubmodule.subtype
  let fV : H.toSubmodule →ₗ[ℂ] (Fin 3 → ℂ) := piVec.comp H.toSubmodule.subtype
  set V : Submodule ℂ (Fin 3 → ℂ) := (LinearMap.ker fO).map fV
  have hK_le : Module.finrank ℂ K ≤ 3 := by
    have := Submodule.finrank_le K; simpa [Module.finrank_fin_fun] using this
  have hV_le : Module.finrank ℂ V ≤ 3 := by
    have := Submodule.finrank_le V; simpa [Module.finrank_fin_fun] using this
  have hV_fin : Module.finrank ℂ V = Module.finrank ℂ (LinearMap.ker fO) := by
    let g := fV.comp (LinearMap.ker fO).subtype
    have hker : LinearMap.ker g = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨⟨x, hx⟩, hxO⟩ hxV
      apply Subtype.ext; apply Subtype.ext
      change x = 0
      apply euclie_ext
      · have : unhat x.toO = 0 := hxO
        rw [← hatMat_unhat x.toO, this, hatMat_zero]; rfl
      · exact hxV
    have hrange : LinearMap.range g = V := by ext v; simp [g, V]
    have h := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange, hker, finrank_bot, add_zero] at h
    exact h
  have hrO : LinearMap.range fO = K := by ext u; simp [fO, K]
  have hrn : Module.finrank ℂ K + Module.finrank ℂ V = 4 := by
    rw [hV_fin, ← hrO, LinearMap.finrank_range_add_finrank_ker fO]
    exact hH
  have hV_mem : ∀ v : Fin 3 → ℂ, v ∈ V ↔ (⟨0, v⟩ : EucLie) ∈ H := by
    intro v
    constructor
    · rintro ⟨⟨x, hx⟩, hxO, rfl⟩
      have hx_eq : x = ⟨0, x.vec⟩ := by
        apply euclie_ext
        · have : unhat x.toO = 0 := hxO
          rw [← hatMat_unhat x.toO, this, hatMat_zero]
        · rfl
      change (⟨0, x.vec⟩ : EucLie) ∈ H
      rwa [← hx_eq]
    · intro hv
      refine ⟨⟨⟨0, v⟩, hv⟩, ?_, rfl⟩
      change unhat 0 = 0
      simp [unhat]
  have hV_inv : ∀ u ∈ K, ∀ v ∈ V, cross u v ∈ V := by
    rintro u ⟨x, hx, rfl⟩ v hv
    rw [hV_mem] at hv ⊢
    have hlie := H.lie_mem hx hv
    have heq : ⁅x, (⟨0, v⟩ : EucLie)⁆ = ⟨0, cross (piO3 x) v⟩ := by
      apply euclie_ext
      · simp
      · simp only [euclie_lie_vec, omat_zero_val, Matrix.zero_mulVec, sub_zero, piO3_apply]
        conv_lhs => rw [← hatMat_unhat x.toO, hatMat_mulVec]
    rwa [← heq]
  have hK_cross : ∀ u ∈ K, ∀ v ∈ K, cross u v ∈ K := by
    rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩
    exact ⟨⁅x, y⁆, H.lie_mem hx hy, piO3_lie x y⟩
  -- Case split on finrank K ∈ {1, 2, 3}
  by_cases hK3 : Module.finrank ℂ K = 3
  · exfalso
    have hK_top : K = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hK3, Module.finrank_fin_fun])
    exact no_1d_ideal V (by omega) (fun u v hv => hV_inv u (by rw [hK_top]; trivial) v hv)
  · by_cases hK1 : Module.finrank ℂ K = 1
    · -- Case (1, 3): V = top, K = span{u}
      let bK := Module.finBasisOfFinrankEq ℂ K hK1
      set u : Fin 3 → ℂ := (bK 0).val
      have hu_ne : u ≠ 0 := by intro h0; exact bK.ne_zero 0 (Subtype.ext h0)
      have hK_span : ∀ w ∈ K, ∃ t : ℂ, w = t • u := fun w hw => by
        refine ⟨bK.repr ⟨w, hw⟩ 0, ?_⟩
        have := (bK.sum_repr ⟨w, hw⟩).symm
        simpa [Fin.sum_univ_one, u] using congr_arg Subtype.val this
      by_cases huu : dot3 u u = 0
      · obtain ⟨a, b, c, d, hq, lam, hlam, hqnv⟩ := exists_qAd_nv u hu_ne huu
        set P := qAd a b c d
        have hP : Pᵀ * P = 1 := qAd_orth hq
        refine ⟨1, P, hP, 0, ?_⟩
        have hle : H.toSubmodule ≤ ((canonEuc 1).map (conjEuc P hP 0).toLieHom).toSubmodule := by
          intro x hx
          obtain ⟨t, ht⟩ := hK_span (piO3 x) ⟨x, hx, rfl⟩
          rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
          simp only [LieEquiv.coe_toLieHom]
          set v' := Pᵀ *ᵥ x.vec
          refine ⟨⟨(t / lam) • hatMat nv, v'⟩, ?_, ?_⟩
          · change _ ∈ (canonEuc 1).toSubmodule
            rw [canonEuc_1_toSubmodule]
            have hdecomp : (⟨(t / lam) • hatMat nv, v'⟩ : EucLie) =
                (t / lam) • ⟨hatMat nv, 0⟩ + v' 0 • ⟨0, e1⟩ + v' 1 • ⟨0, e2⟩ + v' 2 • ⟨0, e3⟩ := by
              apply euclie_ext
              · simp
              · ext i; fin_cases i <;> simp [e1, e2, e3]
            rw [hdecomp]
            exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          · apply euclie_ext
            · rw [conjEuc_toO, map_smul,
                show conjO P hP (hatMat nv) = hatMat (P *ᵥ nv) from conjO_qAd hq nv,
                ← hatMat_smul, hqnv, smul_smul, div_mul_cancel₀ _ hlam, ← ht, piO3_apply, hatMat_unhat]
            · simp only [conjEuc_vec, Matrix.mulVec_zero, sub_zero, v', Matrix.mulVec_mulVec,
                mul_eq_one_comm.mp hP, Matrix.one_mulVec]
        have hfin_eq : Module.finrank ℂ H.toSubmodule =
            Module.finrank ℂ ((canonEuc 1).map (conjEuc P hP 0).toLieHom).toSubmodule := by
          change Module.finrank ℂ H = Module.finrank ℂ ((canonEuc 1).map (conjEuc P hP 0).toLieHom)
          rw [hH, finrank_lieMap, finrank_canonEuc]
        exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle hfin_eq)
      · obtain ⟨r, hr⟩ := exists_sqrt (dot3 u u)
        have hr0 : r ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hr; exact huu hr.symm
        set u' := r⁻¹ • u
        have hu' : dot3 u' u' = 1 := by
          simp only [u', dot3_smul_left, dot3_smul_right, ← hr]; field_simp [hr0]
        obtain ⟨a, b, c, d, hq, hqe1⟩ := exists_qAd_e1 u' hu'
        set P := qAd a b c d
        have hP : Pᵀ * P = 1 := qAd_orth hq
        refine ⟨0, P, hP, 0, ?_⟩
        have hle : H.toSubmodule ≤ ((canonEuc 0).map (conjEuc P hP 0).toLieHom).toSubmodule := by
          intro x hx
          obtain ⟨t, ht⟩ := hK_span (piO3 x) ⟨x, hx, rfl⟩
          rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
          simp only [LieEquiv.coe_toLieHom]
          set v' := Pᵀ *ᵥ x.vec
          refine ⟨⟨(t * r) • hatMat e1, v'⟩, ?_, ?_⟩
          · change _ ∈ (canonEuc 0).toSubmodule
            rw [canonEuc_0_toSubmodule]
            have hdecomp : (⟨(t * r) • hatMat e1, v'⟩ : EucLie) =
                (t * r) • ⟨hatMat e1, 0⟩ + v' 0 • ⟨0, e1⟩ + v' 1 • ⟨0, e2⟩ + v' 2 • ⟨0, e3⟩ := by
              apply euclie_ext
              · simp
              · ext i; fin_cases i <;> simp [e1, e2, e3]
            rw [hdecomp]
            exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          · apply euclie_ext
            · rw [conjEuc_toO, map_smul,
                show conjO P hP (hatMat e1) = hatMat (P *ᵥ e1) from conjO_qAd hq e1,
                ← hatMat_smul, hqe1, smul_smul]
              have htr : t * r * r⁻¹ = t := by field_simp [hr0]
              rw [htr, ← ht, piO3_apply, hatMat_unhat]
            · simp only [conjEuc_vec, Matrix.mulVec_zero, sub_zero, v', Matrix.mulVec_mulVec,
                mul_eq_one_comm.mp hP, Matrix.one_mulVec]
        have hfin_eq : Module.finrank ℂ H.toSubmodule =
            Module.finrank ℂ ((canonEuc 0).map (conjEuc P hP 0).toLieHom).toSubmodule := by
          change Module.finrank ℂ H = Module.finrank ℂ ((canonEuc 0).map (conjEuc P hP 0).toLieHom)
          rw [hH, finrank_lieMap, finrank_canonEuc]
        exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle hfin_eq)
    · -- Case (2, 2): K is a 2D Borel subalgebra, V is 2D K-invariant
      have hK2 : Module.finrank ℂ K = 2 := by omega
      have hV2 : Module.finrank ℂ V = 2 := by omega
      obtain ⟨a, b, c, d, hq, hK_eq⟩ := exists_qAd_borel K hK2 hK_cross
      set P := qAd a b c d
      have hP : Pᵀ * P = 1 := qAd_orth hq
      have hP' : Pᵀᵀ * Pᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hP
      -- Conjugate H by Pᵀ to get H1 with K1 = span{hv, nv}
      set H1 := H.map (conjEuc Pᵀ hP' 0).toLieHom
      have hH1_fin : Module.finrank ℂ H1 = 4 := by rw [finrank_lieMap, hH]
      have hV1_mem : ∀ v : Fin 3 → ℂ, (⟨0, v⟩ : EucLie) ∈ H1 ↔ P *ᵥ v ∈ V := by
        intro v
        simp only [H1, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, hV_mem]
        constructor
        · rintro ⟨x, hx, hPx⟩
          have hxO : x.toO = 0 := by
            have h1 : conjO Pᵀ hP' x.toO = 0 := congr_arg EucLie.toO hPx
            exact (conjO Pᵀ hP').injective (by simp only [LieEquiv.coe_toLieHom]; rw [h1, map_zero])
          have hxv : Pᵀ *ᵥ x.vec = v := by
            have h1 := congr_arg EucLie.vec hPx
            simpa [conjEuc_vec] using h1
          have hx_eq : x = ⟨0, P *ᵥ v⟩ := by
            apply euclie_ext
            · exact hxO
            · rw [← hxv, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hP, Matrix.one_mulVec]
          rwa [← hx_eq]
        · intro hv
          refine ⟨⟨0, P *ᵥ v⟩, hv, ?_⟩
          apply euclie_ext
          · simp
          · simp [Matrix.mulVec_mulVec, hP]
      -- V1 = {v | ⟨0, v⟩ ∈ H1} = V.map (toLin' Pᵀ) has finrank 2 and is invariant under hv, nv
      set V1 : Submodule ℂ (Fin 3 → ℂ) := V.map (Matrix.toLin' Pᵀ)
      have hV1_iff : ∀ v, v ∈ V1 ↔ (⟨0, v⟩ : EucLie) ∈ H1 := by
        intro v
        rw [hV1_mem]
        constructor
        · rintro ⟨w, hw, rfl⟩
          change P *ᵥ (Pᵀ *ᵥ w) ∈ V
          rwa [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hP, Matrix.one_mulVec]
        · intro hv
          refine ⟨P *ᵥ v, hv, ?_⟩
          change Pᵀ *ᵥ (P *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
      have hV1_fin : Module.finrank ℂ V1 = 2 := by
        let eP : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
          { toFun := fun v => Pᵀ *ᵥ v
            invFun := fun v => P *ᵥ v
            left_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hP, Matrix.one_mulVec]
            right_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
            map_add' := fun u v => Matrix.mulVec_add _ _ _
            map_smul' := fun r v => Matrix.mulVec_smul _ _ _ }
        have : V1 = V.map eP.toLinearMap := rfl
        rw [this, LinearEquiv.finrank_map_eq, hV2]
      have hV1_inv_nv : ∀ v ∈ V1, cross nv v ∈ V1 := by
        intro v hv
        rw [hV1_iff, hV1_mem] at hv ⊢
        rw [← qAd_cross hq]
        apply hV_inv (P *ᵥ nv) _ (P *ᵥ v) hv
        rw [hK_eq]
        exact ⟨nv, Submodule.subset_span (by simp), rfl⟩
      -- Prove V1 = span{hv, nv} by showing every v ∈ V1 has v 2 = I * v 1
      have hV1_eq_span : V1 = Submodule.span ℂ {hv, nv} := by
        have hle : V1 ≤ Submodule.span ℂ {hv, nv} := by
          intro v hvV1
          by_cases hphi : v 2 - Complex.I * v 1 = 0
          · have hv2 : v 2 = Complex.I * v 1 := sub_eq_zero.mp hphi
            rw [Submodule.mem_span_pair]
            refine ⟨Complex.I * v 0, v 1, ?_⟩
            ext i; fin_cases i
            · simp [hv, nv]; have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I; linear_combination -v 0 * hi
            · simp [hv, nv]
            · simp [hv, nv, hv2]; ring
          · -- Contradiction: {e1, nv, v} ⊆ V1 are linearly independent, contradicting finrank V1 = 2
            exfalso
            set w1 := cross nv v
            set w2 := cross nv w1
            have hw1 : w1 ∈ V1 := hV1_inv_nv v hvV1
            have hw2 : w2 ∈ V1 := hV1_inv_nv w1 hw1
            have hw2_eq : w2 = (Complex.I * (v 2 - Complex.I * v 1)) • nv := by
              have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
              have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hi2]; ring
              ext i; fin_cases i
              · simp [w2, w1, cross, nv]; ring_nf; rw [hi2]; ring
              · simp [w2, w1, cross, nv]
              · simp [w2, w1, cross, nv]; ring_nf; rw [hi2, hi3]; ring
            have hnv_V1 : nv ∈ V1 := by
              have hne : Complex.I * (v 2 - Complex.I * v 1) ≠ 0 :=
                mul_ne_zero Complex.I_ne_zero hphi
              have h1 : (Complex.I * (v 2 - Complex.I * v 1))⁻¹ • w2 ∈ V1 :=
                Submodule.smul_mem _ _ hw2
              rwa [hw2_eq, smul_smul, inv_mul_cancel₀ hne, one_smul] at h1
            have he1_V1 : e1 ∈ V1 := by
              have hdiff : w1 - (Complex.I * v 0) • nv = (v 2 - Complex.I * v 1) • e1 := by
                have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
                ext i; fin_cases i
                · simp [w1, cross, nv, e1]
                · simp [w1, cross, nv, e1]
                · simp [w1, cross, nv, e1]; linear_combination -v 0 * hi
              have h1 : (v 2 - Complex.I * v 1)⁻¹ • (w1 - (Complex.I * v 0) • nv) ∈ V1 :=
                Submodule.smul_mem _ _ (Submodule.sub_mem _ hw1 (Submodule.smul_mem _ _ hnv_V1))
              rwa [hdiff, smul_smul, inv_mul_cancel₀ hphi, one_smul] at h1
            have hli3 : LinearIndependent ℂ ![e1, nv, v] := by
              rw [Fintype.linearIndependent_iff]
              intro g hg
              have h0 := congr_fun hg 0
              have h1 := congr_fun hg 1
              have h2 := congr_fun hg 2
              simp [Fin.sum_univ_three, e1, nv] at h0 h1 h2
              have hg2 : g 2 = 0 := by
                have hcomb : g 2 * (v 2 - Complex.I * v 1) = 0 := by
                  linear_combination h2 - Complex.I * h1
                exact (mul_eq_zero.mp hcomb).resolve_right hphi
              rw [hg2, zero_mul, add_zero] at h0 h1
              intro k; fin_cases k <;> simp [h0, h1, hg2]
            have hspan3_le : Submodule.span ℂ ({e1, nv, v} : Set (Fin 3 → ℂ)) ≤ V1 := by
              rw [Submodule.span_le]; rintro z (rfl | rfl | rfl) <;> assumption
            have hfin3 : Module.finrank ℂ (Submodule.span ℂ ({e1, nv, v} : Set (Fin 3 → ℂ))) = 3 := by
              have hrange : Set.range ![e1, nv, v] = {e1, nv, v} := by
                ext z; simp; tauto
              rw [← hrange, finrank_span_eq_card hli3, Fintype.card_fin]
            have := Submodule.finrank_mono hspan3_le
            omega
        have hfin_span : Module.finrank ℂ (Submodule.span ℂ ({hv, nv} : Set (Fin 3 → ℂ))) = 2 := by
          have hli : LinearIndependent ℂ ![hv, nv] := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have h0 := congr_fun hg 0
            have h1 := congr_fun hg 1
            simp [Fin.sum_univ_two, hv, nv, Complex.I_ne_zero] at h0 h1
            intro k; fin_cases k <;> simp [h0, h1]
          have hrange : Set.range ![hv, nv] = {hv, nv} := by
            ext z; simp [Fin.exists_fin_two]; tauto
          rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
        exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
      -- Now find lifts x_h = ⟨hatMat hv, vh⟩ and x_n = ⟨hatMat nv, vn⟩ in H1
      have hex_h : ∃ vh : Fin 3 → ℂ, (⟨hatMat hv, vh⟩ : EucLie) ∈ H1 := by
        have hmem : P *ᵥ hv ∈ K := by
          rw [hK_eq]; exact ⟨hv, Submodule.subset_span (by simp), rfl⟩
        obtain ⟨x, hx, hxO⟩ := hmem
        refine ⟨(conjEuc Pᵀ hP' 0 x).vec, ?_⟩
        have h1 : conjEuc Pᵀ hP' 0 x ∈ H1 := by
          rw [LieSubalgebra.mem_map]; exact ⟨x, hx, rfl⟩
        have htoO : (conjEuc Pᵀ hP' 0 x).toO = hatMat hv := by
          simp only [conjEuc_toO]
          have hxO' : x.toO = hatMat (P *ᵥ hv) := by
            rw [← hatMat_unhat x.toO]; exact congr_arg hatMat hxO
          rw [hxO', ← show conjO P hP (hatMat hv) = hatMat (P *ᵥ hv) from conjO_qAd hq hv,
            ← conjO_symm_eq hP]
          exact (conjO P hP).symm_apply_apply (hatMat hv)
        rwa [← htoO]
      have hex_n : ∃ vn : Fin 3 → ℂ, (⟨hatMat nv, vn⟩ : EucLie) ∈ H1 := by
        have hmem : P *ᵥ nv ∈ K := by
          rw [hK_eq]; exact ⟨nv, Submodule.subset_span (by simp), rfl⟩
        obtain ⟨x, hx, hxO⟩ := hmem
        refine ⟨(conjEuc Pᵀ hP' 0 x).vec, ?_⟩
        have h1 : conjEuc Pᵀ hP' 0 x ∈ H1 := by
          rw [LieSubalgebra.mem_map]; exact ⟨x, hx, rfl⟩
        have htoO : (conjEuc Pᵀ hP' 0 x).toO = hatMat nv := by
          simp only [conjEuc_toO]
          have hxO' : x.toO = hatMat (P *ᵥ nv) := by
            rw [← hatMat_unhat x.toO]; exact congr_arg hatMat hxO
          rw [hxO', ← show conjO P hP (hatMat nv) = hatMat (P *ᵥ nv) from conjO_qAd hq nv,
            ← conjO_symm_eq hP]
          exact (conjO P hP).symm_apply_apply (hatMat nv)
        rwa [← htoO]
      obtain ⟨vh, hvh⟩ := hex_h
      obtain ⟨vn, hvn⟩ := hex_n
      -- Use ⁅x_h, x_n⁆ + x_n ∈ H1 to show vn ∈ V1
      have hcomm_mem : ⁅(⟨hatMat hv, vh⟩ : EucLie), (⟨hatMat nv, vn⟩ : EucLie)⁆ + ⟨hatMat nv, vn⟩ ∈ H1 :=
        H1.add_mem (H1.lie_mem hvh hvn) hvn
      have hcomm_eq : ⁅(⟨hatMat hv, vh⟩ : EucLie), (⟨hatMat nv, vn⟩ : EucLie)⁆ + ⟨hatMat nv, vn⟩ =
          ⟨0, cross hv vn - cross nv vh + vn⟩ := by
        apply euclie_ext
        · simp only [euclie_add_toO, euclie_lie_toO, hatMat_lie, cross_hv_nv]
          rw [← hatMat_add, neg_add_cancel, hatMat_zero]
        · simp only [euclie_add_vec, euclie_lie_vec, hatMat_mulVec]
      rw [hcomm_eq, ← hV1_iff, hV1_eq_span, Submodule.mem_span_pair] at hcomm_mem
      obtain ⟨α, β, hab⟩ := hcomm_mem
      have hphi_vn : vn 2 - Complex.I * vn 1 = 0 := by
        have h1 := congr_fun hab 1
        have h2 := congr_fun hab 2
        simp [cross, hv, nv] at h1 h2
        have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have h2x : 2 * (vn 2 - Complex.I * vn 1) = 0 := by
          linear_combination -h2 + Complex.I * h1 + (vn 2 - vh 0) * (hi + 1)
        exact (mul_eq_zero.mp h2x).resolve_left two_ne_zero
      have hvn_V1 : vn ∈ V1 := by
        rw [hV1_eq_span, Submodule.mem_span_pair]
        refine ⟨Complex.I * vn 0, vn 1, ?_⟩
        ext i; fin_cases i
        · simp [hv, nv]; have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I; linear_combination -vn 0 * hi
        · simp [hv, nv]
        · simp [hv, nv]; linear_combination -hphi_vn
      have hnv0_H1 : (⟨hatMat nv, 0⟩ : EucLie) ∈ H1 := by
        have h1 := H1.sub_mem hvn ((hV1_iff vn).mp hvn_V1)
        have h2 : (⟨hatMat nv, vn⟩ : EucLie) - ⟨0, vn⟩ = ⟨hatMat nv, 0⟩ := by
          apply euclie_ext <;> simp
        rwa [h2] at h1
      -- Choose translation c0 so that vh - cross hv c0 ∈ V1
      set φh := vh 2 - Complex.I * vh 1
      set c0 : Fin 3 → ℂ := ![0, (Complex.I / 2) * φh, (1 / 2) * φh]
      have hI1 : (1 : Matrix (Fin 3) (Fin 3) ℂ)ᵀ * 1 = 1 := by simp
      set H2 := H1.map (conjEuc 1 hI1 c0).toLieHom
      have hH2_fin : Module.finrank ℂ H2 = 4 := by rw [finrank_lieMap, hH1_fin]
      -- Show canonEuc 2 ≤ H2
      have hv_H2 : ∀ v ∈ V1, (⟨0, v⟩ : EucLie) ∈ H2 := by
        intro v hvV
        rw [LieSubalgebra.mem_map]
        simp only [LieEquiv.coe_toLieHom]
        refine ⟨⟨0, v⟩, (hV1_iff v).mp hvV, ?_⟩
        apply euclie_ext <;> simp
      have hhv_V1 : hv ∈ V1 := by rw [hV1_eq_span]; exact Submodule.subset_span (by simp)
      have hnv_V1' : nv ∈ V1 := by rw [hV1_eq_span]; exact Submodule.subset_span (by simp)
      have hphi_sub : ∀ w : Fin 3 → ℂ, w 2 - Complex.I * w 1 = 0 → w ∈ V1 := by
        intro w hw
        rw [hV1_eq_span, Submodule.mem_span_pair]
        refine ⟨Complex.I * w 0, w 1, ?_⟩
        ext i; fin_cases i
        · simp [hv, nv]; have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I; linear_combination -w 0 * hi
        · simp [hv, nv]
        · simp [hv, nv]; linear_combination -hw
      have hnv_H2 : (⟨hatMat nv, 0⟩ : EucLie) ∈ H2 := by
        have h1 : conjEuc 1 hI1 c0 ⟨hatMat nv, 0⟩ ∈ H2 := by
          rw [LieSubalgebra.mem_map]; exact ⟨_, hnv0_H1, rfl⟩
        have h1eq : conjEuc 1 hI1 c0 ⟨hatMat nv, 0⟩ = ⟨hatMat nv, -cross nv c0⟩ := by
          apply euclie_ext
          · apply omat_ext; simp
          · simp [hatMat_mulVec]
        rw [h1eq] at h1
        have hcr_V1 : cross nv c0 ∈ V1 := by
          apply hphi_sub
          simp [cross, nv, c0]
        have h2 := H2.add_mem h1 (hv_H2 _ hcr_V1)
        have h2eq : (⟨hatMat nv, -cross nv c0⟩ : EucLie) + ⟨0, cross nv c0⟩ = ⟨hatMat nv, 0⟩ := by
          apply euclie_ext <;> simp
        rwa [h2eq] at h2
      have hhv_H2 : (⟨hatMat hv, 0⟩ : EucLie) ∈ H2 := by
        have h1 : conjEuc 1 hI1 c0 ⟨hatMat hv, vh⟩ ∈ H2 := by
          rw [LieSubalgebra.mem_map]; exact ⟨_, hvh, rfl⟩
        have h1eq : conjEuc 1 hI1 c0 ⟨hatMat hv, vh⟩ = ⟨hatMat hv, vh - cross hv c0⟩ := by
          apply euclie_ext
          · apply omat_ext; simp
          · simp [hatMat_mulVec]
        rw [h1eq] at h1
        have hdiff_V1 : vh - cross hv c0 ∈ V1 := by
          apply hphi_sub
          simp only [Pi.sub_apply, cross, hv, c0, φh, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination (vh 2 - Complex.I * vh 1) * (hi + 1)
        have h2 := H2.sub_mem h1 (hv_H2 _ hdiff_V1)
        have h2eq : (⟨hatMat hv, vh - cross hv c0⟩ : EucLie) - ⟨0, vh - cross hv c0⟩ = ⟨hatMat hv, 0⟩ := by
          apply euclie_ext <;> simp
        rwa [h2eq] at h2
      have hle2 : (canonEuc 2).toSubmodule ≤ H2.toSubmodule := by
        rw [canonEuc_2_toSubmodule, Submodule.span_le]
        rintro x (rfl | rfl | rfl | rfl)
        · exact hhv_H2
        · exact hnv_H2
        · exact hv_H2 hv hhv_V1
        · exact hv_H2 nv hnv_V1'
      have hH2_eq : canonEuc 2 = H2 :=
        LieSubalgebra.toSubmodule_injective
          (Submodule.eq_of_le_of_finrank_eq hle2 (by
            change Module.finrank ℂ (canonEuc 2) = Module.finrank ℂ H2
            rw [finrank_canonEuc, hH2_fin]))
      -- Invert: H = H2.map (conjEuc P hP (-(P *ᵥ c0)))
      refine ⟨2, P, hP, -(P *ᵥ c0), ?_⟩
      rw [hH2_eq]
      have hcomp : ∀ x : EucLie, conjEuc P hP (-(P *ᵥ c0)) (conjEuc 1 hI1 c0 (conjEuc Pᵀ hP' 0 x)) = x := by
        intro x
        have h1 := conjEuc_mul hP hI1 (-(P *ᵥ c0)) c0 (conjEuc Pᵀ hP' 0 x)
        simp only [Matrix.mul_one, neg_add_cancel] at h1
        rw [← h1]
        have h2 := conjEuc_mul hP hP' 0 0 x
        simp only [Matrix.mulVec_zero, add_zero] at h2
        have hPP' : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
        rw [← h2]
        apply euclie_ext
        · apply omat_ext; simp [hPP']
        · simp [hPP']
      ext x
      simp only [H2, H1, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
      constructor
      · intro hx
        refine ⟨conjEuc 1 hI1 c0 (conjEuc Pᵀ hP' 0 x), ⟨conjEuc Pᵀ hP' 0 x, ⟨x, hx, rfl⟩, rfl⟩,
          hcomp x⟩
      · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        rwa [hcomp y]

end OMA.P_mo_369502

theorem OMA.solution : type_of% @OMA.S_mo_369502.main := by
  refine ⟨OMA.P_mo_369502.finrank_canonO4, ?_, OMA.P_mo_369502.finrank_canonEuc, ?_⟩
  · intro H
    constructor
    · intro hH
      obtain ⟨i, P, hP, heq⟩ := OMA.P_mo_369502.classify_o4 H hH
      refine ⟨i, ⟨P, hP, heq⟩, ?_⟩
      rintro j ⟨Q, hQ, heq'⟩
      exact OMA.P_mo_369502.canonO4_unique hQ hP (heq'.symm.trans heq)
    · rintro ⟨i, ⟨P, hP, rfl⟩, _⟩
      rw [OMA.P_mo_369502.finrank_lieMap, OMA.P_mo_369502.finrank_canonO4]
  · intro H
    constructor
    · intro hH
      obtain ⟨i, P, hP, c, heq⟩ := OMA.P_mo_369502.classify_euc H hH
      refine ⟨i, ⟨P, hP, c, heq⟩, ?_⟩
      rintro j ⟨Q, hQ, d, heq'⟩
      exact OMA.P_mo_369502.canonEuc_unique hQ hP d c (heq'.symm.trans heq)
    · rintro ⟨i, ⟨P, hP, c, rfl⟩, _⟩
      rw [OMA.P_mo_369502.finrank_lieMap, OMA.P_mo_369502.finrank_canonEuc]
