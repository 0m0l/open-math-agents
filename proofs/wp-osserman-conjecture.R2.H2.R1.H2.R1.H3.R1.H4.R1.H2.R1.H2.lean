import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2

open scoped BigOperators
open Matrix

abbrev V8 := Fin 8 → ℝ
abbrev M8 := Matrix (Fin 8) (Fin 8) ℝ

def piPerm : Fin 7 → Fin 8 → Fin 8 :=
  ![![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]]

def sigSign : Fin 7 → Fin 8 → ℤ :=
  ![![-1, 1, -1, 1, -1, 1, -1, 1],
    ![-1, 1, 1, -1, -1, 1, 1, -1],
    ![1, 1, -1, -1, -1, -1, 1, 1],
    ![-1, 1, 1, -1, 1, -1, -1, 1],
    ![-1, -1, -1, -1, 1, 1, 1, 1],
    ![-1, 1, -1, 1, 1, -1, 1, -1],
    ![1, 1, -1, -1, 1, 1, -1, -1]]

def Lz (s : Fin 7) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => if j = piPerm s i then sigSign s i else 0

private theorem Lz_skew : ∀ s : Fin 7, (Lz s).transpose = -Lz s := by
  decide +kernel

private theorem Lz_sq : ∀ s : Fin 7, Lz s * Lz s = -1 := by
  decide +kernel

private theorem Lz_anti_0 : ∀ t : Fin 7, (0 : Fin 7) ≠ t → Lz 0 * Lz t = -(Lz t * Lz 0) := by
  decide +kernel

private theorem Lz_anti_1 : ∀ t : Fin 7, (1 : Fin 7) ≠ t → Lz 1 * Lz t = -(Lz t * Lz 1) := by
  decide +kernel

private theorem Lz_anti_2 : ∀ t : Fin 7, (2 : Fin 7) ≠ t → Lz 2 * Lz t = -(Lz t * Lz 2) := by
  decide +kernel

private theorem Lz_anti_3 : ∀ t : Fin 7, (3 : Fin 7) ≠ t → Lz 3 * Lz t = -(Lz t * Lz 3) := by
  decide +kernel

private theorem Lz_anti_4 : ∀ t : Fin 7, (4 : Fin 7) ≠ t → Lz 4 * Lz t = -(Lz t * Lz 4) := by
  decide +kernel

private theorem Lz_anti_5 : ∀ t : Fin 7, (5 : Fin 7) ≠ t → Lz 5 * Lz t = -(Lz t * Lz 5) := by
  decide +kernel

private theorem Lz_anti_6 : ∀ t : Fin 7, (6 : Fin 7) ≠ t → Lz 6 * Lz t = -(Lz t * Lz 6) := by
  decide +kernel

private theorem Lz_anti (s t : Fin 7) (h : s ≠ t) : Lz s * Lz t = -(Lz t * Lz s) := by
  fin_cases s
  · exact Lz_anti_0 t h
  · exact Lz_anti_1 t h
  · exact Lz_anti_2 t h
  · exact Lz_anti_3 t h
  · exact Lz_anti_4 t h
  · exact Lz_anti_5 t h
  · exact Lz_anti_6 t h

def dAz : Fin 8 → ℤ := ![1, 1, 1, 1, -1, -1, -1, -1]
def dBz : Fin 8 → ℤ := ![-1, -1, 1, 1, -1, -1, 1, 1]

private theorem Lz_diagA : Lz 0 * Lz 1 * Lz 2 = Matrix.diagonal dAz := by
  decide +kernel

private theorem Lz_diagB : Lz 0 * Lz 3 * Lz 4 = Matrix.diagonal dBz := by
  decide +kernel

noncomputable def Lr (s : Fin 7) : M8 :=
  (Int.castRingHom ℝ).mapMatrix (Lz s)

lemma Lr_apply (s : Fin 7) (i j : Fin 8) :
    Lr s i j = if j = piPerm s i then (sigSign s i : ℝ) else 0 := by
  simp only [Lr, RingHom.mapMatrix_apply, Matrix.map_apply, Lz, Matrix.of_apply]
  split_ifs <;> simp

lemma Lr_skew (s : Fin 7) : (Lr s).transpose = -Lr s := by
  ext i j
  have h := congrFun (congrFun (Lz_skew s) i) j
  simp only [Lr, RingHom.mapMatrix_apply, Matrix.transpose_apply, Matrix.neg_apply,
    Matrix.map_apply] at h ⊢
  rw [h, map_neg]

lemma Lr_sq (s : Fin 7) : Lr s * Lr s = -1 := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (Lz_sq s)
  simpa only [Lr, map_mul, map_neg, map_one] using h

lemma Lr_anti (s t : Fin 7) (hst : s ≠ t) : Lr s * Lr t = -(Lr t * Lr s) := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (Lz_anti s t hst)
  simpa only [Lr, map_mul, map_neg] using h

lemma Lr_apply_col (s : Fin 7) (k j : Fin 8) :
    Lr s k j = -(if k = piPerm s j then (sigSign s j : ℝ) else 0) := by
  have h := congrFun (congrFun (Lr_skew s) j) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  rw [h, Lr_apply]

lemma mul_Lr_apply (M : M8) (s : Fin 7) (i j : Fin 8) :
    (M * Lr s) i j = -(sigSign s j : ℝ) * M i (piPerm s j) := by
  simp only [Matrix.mul_apply, Lr_apply_col]
  have : ∀ k : Fin 8, M i k * -(if k = piPerm s j then (sigSign s j : ℝ) else 0) =
      if k = piPerm s j then -(sigSign s j : ℝ) * M i k else 0 := by
    intro k
    split_ifs <;> ring
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma Lr_mul_apply (s : Fin 7) (M : M8) (i j : Fin 8) :
    (Lr s * M) i j = (sigSign s i : ℝ) * M (piPerm s i) j := by
  simp only [Matrix.mul_apply, Lr_apply]
  have : ∀ k : Fin 8, (if k = piPerm s i then (sigSign s i : ℝ) else 0) * M k j =
      if k = piPerm s i then (sigSign s i : ℝ) * M k j else 0 := by
    intro k
    split_ifs <;> ring
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma Lr_conj_eq {X : M8} {s : Fin 7} (h : X * Lr s = -(Lr s * X)) :
    Lr s * X * Lr s = X := by
  calc Lr s * X * Lr s = Lr s * (X * Lr s) := by simp only [Matrix.mul_assoc]
    _ = Lr s * -(Lr s * X) := by rw [h]
    _ = -((Lr s * Lr s) * X) := by
      rw [Matrix.mul_neg, Matrix.mul_assoc]
    _ = X := by rw [Lr_sq s, Matrix.neg_mul, Matrix.one_mul, neg_neg]

lemma Lr_step_entry {X : M8} {s : Fin 7} (h : X * Lr s = -(Lr s * X)) (i j : Fin 8) :
    X i j = -(sigSign s i : ℝ) * (sigSign s j : ℝ) * X (piPerm s i) (piPerm s j) := by
  have hc := congrFun (congrFun (Lr_conj_eq h) i) j
  rw [← hc, mul_Lr_apply, Lr_mul_apply]
  ring

lemma diag_anticomm_three {X A B C : M8} {d : Fin 8 → ℤ}
    (hA : X * A = -(A * X)) (hB : X * B = -(B * X)) (hC : X * C = -(C * X))
    (hD : A * B * C = (Int.castRingHom ℝ).mapMatrix (Matrix.diagonal d)) (i j : Fin 8) :
    ((d i : ℝ) + (d j : ℝ)) * X i j = 0 := by
  let D : M8 := (Int.castRingHom ℝ).mapMatrix (Matrix.diagonal d)
  have hXD : X * D = -(D * X) := by
    dsimp only [D]
    rw [← hD]
    calc X * (A * B * C) = (X * A) * B * C := by simp only [Matrix.mul_assoc]
      _ = -(A * (X * B) * C) := by
        rw [hA]
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = A * B * (X * C) := by
        rw [hB]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -((A * B * C) * X) := by
        rw [hC]
        simp only [Matrix.mul_neg, Matrix.mul_assoc]
  have hD_apply : ∀ p q : Fin 8, D p q = if p = q then (d p : ℝ) else 0 := by
    intro p q
    simp only [D, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hij := congrFun (congrFun hXD i) j
  simp only [Matrix.mul_apply, Matrix.neg_apply, hD_apply] at hij
  have eL : ∑ k : Fin 8, X i k * (if k = j then (d k : ℝ) else 0) = X i j * (d j : ℝ) := by
    have : ∀ k : Fin 8, X i k * (if k = j then (d k : ℝ) else 0) =
        if k = j then X i k * (d k : ℝ) else 0 := fun k => by split_ifs <;> ring
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have eR : ∑ k : Fin 8, (if i = k then (d i : ℝ) else 0) * X k j = (d i : ℝ) * X i j := by
    have : ∀ k : Fin 8, (if i = k then (d i : ℝ) else 0) * X k j =
        if i = k then (d i : ℝ) * X k j else 0 := fun k => by split_ifs <;> ring
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [eL, eR] at hij
  linarith

lemma anticomm_five {X : M8}
    (h0 : X * Lr 0 = -(Lr 0 * X)) (h1 : X * Lr 1 = -(Lr 1 * X))
    (h2 : X * Lr 2 = -(Lr 2 * X)) (h3 : X * Lr 3 = -(Lr 3 * X))
    (h4 : X * Lr 4 = -(Lr 4 * X)) :
    X = (-X 0 6) • Lr 5 + (X 0 7) • Lr 6 := by
  let a : ℝ := -X 0 6
  let b : ℝ := X 0 7
  let Z : M8 := X - (a • Lr 5 + b • Lr 6)
  have hZ_of : ∀ (s : Fin 7), s ≠ 5 → s ≠ 6 → X * Lr s = -(Lr s * X) →
      Z * Lr s = -(Lr s * Z) := by
    intro s hs5 hs6 hX
    have h5 := Lr_anti 5 s hs5.symm
    have h6 := Lr_anti 6 s hs6.symm
    simp only [Z, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, hX, h5, h6, smul_neg]
    ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hDA_eq : Lr 0 * Lr 1 * Lr 2 = (Int.castRingHom ℝ).mapMatrix (Matrix.diagonal dAz) := by
    have h := congrArg ((Int.castRingHom ℝ).mapMatrix) Lz_diagA
    simpa only [Lr, map_mul] using h
  have hDB_eq : Lr 0 * Lr 3 * Lr 4 = (Int.castRingHom ℝ).mapMatrix (Matrix.diagonal dBz) := by
    have h := congrArg ((Int.castRingHom ℝ).mapMatrix) Lz_diagB
    simpa only [Lr, map_mul] using h
  have hZ0 : Z * Lr 0 = -(Lr 0 * Z) := hZ_of 0 (by decide) (by decide) h0
  have hZ1 : Z * Lr 1 = -(Lr 1 * Z) := hZ_of 1 (by decide) (by decide) h1
  have hZ2 : Z * Lr 2 = -(Lr 2 * Z) := hZ_of 2 (by decide) (by decide) h2
  have hZ3 : Z * Lr 3 = -(Lr 3 * Z) := hZ_of 3 (by decide) (by decide) h3
  have hZ4 : Z * Lr 4 = -(Lr 4 * Z) := hZ_of 4 (by decide) (by decide) h4
  have hZA := diag_anticomm_three hZ0 hZ1 hZ2 hDA_eq
  have hZB := diag_anticomm_three hZ0 hZ3 hZ4 hDB_eq
  have row0 : ∀ j : Fin 8, Z 0 j = 0 := by
    intro j
    fin_cases j
    · change Z 0 0 = 0
      have h := hZA 0 0
      rw [show dAz 0 = 1 from rfl] at h
      push_cast at h
      linarith
    · change Z 0 1 = 0
      have h := hZA 0 1
      rw [show dAz 0 = 1 from rfl, show dAz 1 = 1 from rfl] at h
      push_cast at h
      linarith
    · change Z 0 2 = 0
      have h := hZA 0 2
      rw [show dAz 0 = 1 from rfl, show dAz 2 = 1 from rfl] at h
      push_cast at h
      linarith
    · change Z 0 3 = 0
      have h := hZA 0 3
      rw [show dAz 0 = 1 from rfl, show dAz 3 = 1 from rfl] at h
      push_cast at h
      linarith
    · change Z 0 4 = 0
      have h := hZB 0 4
      rw [show dBz 0 = -1 from rfl, show dBz 4 = -1 from rfl] at h
      push_cast at h
      linarith
    · change Z 0 5 = 0
      have h := hZB 0 5
      rw [show dBz 0 = -1 from rfl, show dBz 5 = -1 from rfl] at h
      push_cast at h
      linarith
    · change Z 0 6 = 0
      have e5 : Lr 5 0 6 = -1 := by
        rw [Lr_apply, show piPerm 5 0 = 6 from rfl, if_pos rfl, show sigSign 5 0 = -1 from rfl]
        norm_num
      have e6 : Lr 6 0 6 = 0 := by
        rw [Lr_apply, show piPerm 6 0 = 7 from rfl, if_neg (by decide)]
      simp only [Z, a, b, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        e5, e6]
      ring
    · change Z 0 7 = 0
      have e5 : Lr 5 0 7 = 0 := by
        rw [Lr_apply, show piPerm 5 0 = 6 from rfl, if_neg (by decide)]
      have e6 : Lr 6 0 7 = 1 := by
        rw [Lr_apply, show piPerm 6 0 = 7 from rfl, if_pos rfl, show sigSign 6 0 = 1 from rfl]
        norm_num
      simp only [Z, a, b, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        e5, e6]
      ring
  have row1 : ∀ j : Fin 8, Z 1 j = 0 := fun j => by
    rw [Lr_step_entry hZ0 1 j]
    have : piPerm 0 1 = 0 := rfl
    rw [this, row0, mul_zero]
  have row2 : ∀ j : Fin 8, Z 2 j = 0 := fun j => by
    rw [Lr_step_entry hZ1 2 j]
    have : piPerm 1 2 = 0 := rfl
    rw [this, row0, mul_zero]
  have row3 : ∀ j : Fin 8, Z 3 j = 0 := fun j => by
    rw [Lr_step_entry hZ2 3 j]
    have : piPerm 2 3 = 0 := rfl
    rw [this, row0, mul_zero]
  have row4 : ∀ j : Fin 8, Z 4 j = 0 := fun j => by
    rw [Lr_step_entry hZ3 4 j]
    have : piPerm 3 4 = 0 := rfl
    rw [this, row0, mul_zero]
  have row5 : ∀ j : Fin 8, Z 5 j = 0 := fun j => by
    rw [Lr_step_entry hZ4 5 j]
    have : piPerm 4 5 = 0 := rfl
    rw [this, row0, mul_zero]
  have row6 : ∀ j : Fin 8, Z 6 j = 0 := fun j => by
    rw [Lr_step_entry hZ3 6 j]
    have : piPerm 3 6 = 2 := rfl
    rw [this, row2, mul_zero]
  have row7 : ∀ j : Fin 8, Z 7 j = 0 := fun j => by
    rw [Lr_step_entry hZ3 7 j]
    have : piPerm 3 7 = 3 := rfl
    rw [this, row3, mul_zero]
  have hZ_zero : Z = 0 := by
    ext i j
    fin_cases i
    · exact row0 j
    · exact row1 j
    · exact row2 j
    · exact row3 j
    · exact row4 j
    · exact row5 j
    · exact row6 j
    · exact row7 j
  exact sub_eq_zero.1 hZ_zero

lemma plane56_skew (u v : ℝ) :
    (u • Lr 5 + v • Lr 6).transpose = -(u • Lr 5 + v • Lr 6) := by
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Lr_skew, smul_neg, neg_add_rev]
  abel

lemma plane56_anticomm (u v u' v' : ℝ) :
    (u • Lr 5 + v • Lr 6) * (u' • Lr 5 + v' • Lr 6) +
      (u' • Lr 5 + v' • Lr 6) * (u • Lr 5 + v • Lr 6) =
      (-2 * (u * u' + v * v')) • (1 : M8) := by
  have h56 : Lr 5 * Lr 6 = -(Lr 6 * Lr 5) := Lr_anti 5 6 (by decide)
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Lr_sq, h56, smul_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

lemma plane56_sq {u v : ℝ} (huv : u * u + v * v = 1) :
    (u • Lr 5 + v • Lr 6) * (u • Lr 5 + v • Lr 6) = -1 := by
  have h := plane56_anticomm u v u v
  rw [huv, mul_one] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hij ⊢
  linarith

lemma plane56_norm_of_sq {u v : ℝ}
    (h : (u • Lr 5 + v • Lr 6) * (u • Lr 5 + v • Lr 6) = -1) :
    u * u + v * v = 1 := by
  have hp := plane56_anticomm u v u v
  rw [h] at hp
  have h00 := congrFun (congrFun hp 0) 0
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    smul_eq_mul] at h00
  linarith

lemma plane56_orth_of_anti {u v u' v' : ℝ}
    (h : (u • Lr 5 + v • Lr 6) * (u' • Lr 5 + v' • Lr 6) =
      -((u' • Lr 5 + v' • Lr 6) * (u • Lr 5 + v • Lr 6))) :
    u * u' + v * v' = 0 := by
  have hp := plane56_anticomm u v u' v'
  rw [h, neg_add_cancel] at hp
  have h00 := congrFun (congrFun hp 0) 0
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
  linarith

lemma skew_dot {A : M8} (hA : A.transpose = -A) (u v : V8) :
    u ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ A *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]

lemma skew_self {A : M8} (hA : A.transpose = -A) (u : V8) :
    u ⬝ᵥ A *ᵥ u = 0 := by
  linarith [skew_dot hA u u]

lemma sym_dot {S : M8} (hS : S.transpose = S) (u v : V8) :
    u ⬝ᵥ S *ᵥ v = v ⬝ᵥ S *ᵥ u := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]

lemma iso_dot {K : M8} (hK1 : K.transpose = -K) (hK2 : K * K = -1) (u v : V8) :
    (K *ᵥ u) ⬝ᵥ (K *ᵥ v) = u ⬝ᵥ v := by
  rw [skew_dot hK1 (K *ᵥ u) v, Matrix.mulVec_mulVec, hK2, Matrix.neg_mulVec, Matrix.one_mulVec,
    dotProduct_neg, neg_neg, dotProduct_comm]

lemma sq_mv {K : M8} (hK : K * K = -1) (v : V8) : K *ᵥ (K *ᵥ v) = -v := by
  rw [Matrix.mulVec_mulVec, hK, Matrix.neg_mulVec, Matrix.one_mulVec]

lemma anti_mv {K1 K2 : M8} (h : K1 * K2 = -(K2 * K1)) (v : V8) :
    K1 *ᵥ (K2 *ᵥ v) = -(K2 *ᵥ (K1 *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec, h, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]

lemma exists_unit_col {P : M8} (hP : P ≠ 0) :
    ∃ (j : Fin 8) (r : ℝ),
      let u : V8 := r • fun i => P i j
      u ⬝ᵥ u = 1 := by
  have hex : ∃ i j : Fin 8, P i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (Matrix.ext fun i j => h i j)
  obtain ⟨i, j, hij⟩ := hex
  let v : V8 := fun k => P k j
  have hv0 : v ≠ 0 := fun h => hij (congrFun h i)
  have hne : v ⬝ᵥ v ≠ 0 := fun h => hv0 (dotProduct_self_eq_zero.1 h)
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ => mul_self_nonneg (v k)
  have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne hnn hne.symm
  refine ⟨j, (Real.sqrt (v ⬝ᵥ v))⁻¹, ?_⟩
  change ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) = 1
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hne]

lemma mulVec_col (A P : M8) (j : Fin 8) (r : ℝ) :
    A *ᵥ (r • fun i => P i j) = r • fun i => (A * P) i j := by
  rw [Matrix.mulVec_smul]
  rfl

lemma exists_unit_of_mul {P : M8} (hP : P ≠ 0) :
    ∃ u : V8, u ⬝ᵥ u = 1 ∧ ∀ A : M8, (A * P = P → A *ᵥ u = u) ∧ (A * P = -P → A *ᵥ u = -u) := by
  obtain ⟨j, r, hu⟩ := exists_unit_col hP
  refine ⟨r • fun i => P i j, hu, fun A => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [mulVec_col, h]
  · rw [mulVec_col, h]
    ext i
    simp only [Matrix.neg_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring

def qVec (J0 J1 : M8) (u : V8) : Fin 4 → V8 :=
  ![u, J0 *ᵥ u, J1 *ᵥ u, J0 *ᵥ (J1 *ᵥ u)]

lemma qVec_orthonormal {J0 J1 : M8} (h0s : J0.transpose = -J0) (h1s : J1.transpose = -J1)
    (h0q : J0 * J0 = -1) (h1q : J1 * J1 = -1) (h01 : J0 * J1 = -(J1 * J0))
    {u : V8} (hu : u ⬝ᵥ u = 1) (a b : Fin 4) :
    qVec J0 J1 u a ⬝ᵥ qVec J0 J1 u b = if a = b then 1 else 0 := by
  have h01s : (J0 * J1).transpose = -(J0 * J1) := by
    rw [Matrix.transpose_mul, h0s, h1s, neg_mul_neg, h01, neg_neg]
  have d11 : (J0 *ᵥ u) ⬝ᵥ (J0 *ᵥ u) = 1 := by rw [iso_dot h0s h0q, hu]
  have d22 : (J1 *ᵥ u) ⬝ᵥ (J1 *ᵥ u) = 1 := by rw [iso_dot h1s h1q, hu]
  have d33 : (J0 *ᵥ (J1 *ᵥ u)) ⬝ᵥ (J0 *ᵥ (J1 *ᵥ u)) = 1 := by rw [iso_dot h0s h0q, d22]
  have d01 : u ⬝ᵥ (J0 *ᵥ u) = 0 := skew_self h0s u
  have d02 : u ⬝ᵥ (J1 *ᵥ u) = 0 := skew_self h1s u
  have d03 : u ⬝ᵥ (J0 *ᵥ (J1 *ᵥ u)) = 0 := by
    rw [Matrix.mulVec_mulVec]
    exact skew_self h01s u
  have d12 : (J0 *ᵥ u) ⬝ᵥ (J1 *ᵥ u) = 0 := by
    have := skew_dot h0s u (J1 *ᵥ u)
    rw [d03, dotProduct_comm (J1 *ᵥ u) (J0 *ᵥ u)] at this
    linarith
  have d13 : (J0 *ᵥ u) ⬝ᵥ (J0 *ᵥ (J1 *ᵥ u)) = 0 := by
    rw [iso_dot h0s h0q]
    exact d02
  have d23 : (J1 *ᵥ u) ⬝ᵥ (J0 *ᵥ (J1 *ᵥ u)) = 0 := by
    rw [anti_mv h01 u, dotProduct_neg, iso_dot h1s h1q, d01, neg_zero]
  have d10 : (J0 *ᵥ u) ⬝ᵥ u = 0 := by rw [dotProduct_comm, d01]
  have d20 : (J1 *ᵥ u) ⬝ᵥ u = 0 := by rw [dotProduct_comm, d02]
  have d30 : (J0 *ᵥ (J1 *ᵥ u)) ⬝ᵥ u = 0 := by rw [dotProduct_comm, d03]
  have d21 : (J1 *ᵥ u) ⬝ᵥ (J0 *ᵥ u) = 0 := by rw [dotProduct_comm, d12]
  have d31 : (J0 *ᵥ (J1 *ᵥ u)) ⬝ᵥ (J0 *ᵥ u) = 0 := by rw [dotProduct_comm, d13]
  have d32 : (J0 *ᵥ (J1 *ᵥ u)) ⬝ᵥ (J1 *ᵥ u) = 0 := by rw [dotProduct_comm, d23]
  fin_cases a <;> fin_cases b
  · exact hu
  · exact d01
  · exact d02
  · exact d03
  · exact d10
  · exact d11
  · exact d12
  · exact d13
  · exact d20
  · exact d21
  · exact d22
  · exact d23
  · exact d30
  · exact d31
  · exact d32
  · exact d33

def bVec (J0 J1 : M8) (up um : V8) : Fin 8 → V8 :=
  ![up, J0 *ᵥ up, J1 *ᵥ up, J0 *ᵥ (J1 *ᵥ up),
    um, J0 *ᵥ um, J1 *ᵥ um, J0 *ᵥ (J1 *ᵥ um)]

lemma bVec_0 (J0 J1 : M8) (up um : V8) : bVec J0 J1 up um 0 = up := rfl
lemma bVec_1 (J0 J1 : M8) (up um : V8) : bVec J0 J1 up um 1 = J0 *ᵥ up := rfl
lemma bVec_2 (J0 J1 : M8) (up um : V8) : bVec J0 J1 up um 2 = J1 *ᵥ up := rfl
lemma bVec_3 (J0 J1 : M8) (up um : V8) : bVec J0 J1 up um 3 = J0 *ᵥ (J1 *ᵥ up) := rfl
lemma bVec_4 (J0 J1 : M8) (up um : V8) : bVec J0 J1 up um 4 = um := rfl
lemma bVec_5 (J0 J1 : M8) (up um : V8) : bVec J0 J1 up um 5 = J0 *ᵥ um := rfl
lemma bVec_6 (J0 J1 : M8) (up um : V8) : bVec J0 J1 up um 6 = J1 *ᵥ um := rfl
lemma bVec_7 (J0 J1 : M8) (up um : V8) : bVec J0 J1 up um 7 = J0 *ᵥ (J1 *ᵥ um) := rfl

lemma neg_neg_one_smul (v : V8) : -((-1 : ℤ) : ℝ) • v = v := by
  simp

lemma neg_pos_one_smul (v : V8) : -((1 : ℤ) : ℝ) • v = -v := by
  simp

def mkBasis (J0 J1 : M8) (up um : V8) : M8 :=
  Matrix.of fun i j => bVec J0 J1 up um j i

lemma prod3_props {J0 J1 J2 : M8}
    (h0s : J0.transpose = -J0) (h1s : J1.transpose = -J1) (h2s : J2.transpose = -J2)
    (h0q : J0 * J0 = -1) (h1q : J1 * J1 = -1) (h2q : J2 * J2 = -1)
    (h01 : J0 * J1 = -(J1 * J0)) (h02 : J0 * J2 = -(J2 * J0)) (h12 : J1 * J2 = -(J2 * J1)) :
    let W := J0 * J1 * J2
    W.transpose = W ∧ W * W = 1 ∧ W * J0 = J0 * W ∧ W * J1 = J1 * W ∧ W * J2 = J2 * W := by
  have h10 : J1 * J0 = -(J0 * J1) := by rw [h01, neg_neg]
  have h20 : J2 * J0 = -(J0 * J2) := by rw [h02, neg_neg]
  have h21 : J2 * J1 = -(J1 * J2) := by rw [h12, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (J0 * J1 * J2).transpose = J2.transpose * (J1.transpose * J0.transpose) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -(J2 * (J1 * J0)) := by
          rw [h0s, h1s, h2s]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      _ = J2 * (J0 * J1) := by rw [h10, Matrix.mul_neg, neg_neg]
      _ = -(J0 * (J2 * J1)) := by
          rw [← Matrix.mul_assoc, h20, Matrix.neg_mul, Matrix.mul_assoc]
      _ = J0 * J1 * J2 := by rw [h21, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  · calc (J0 * J1 * J2) * (J0 * J1 * J2)
        = J0 * J1 * (J2 * J0) * J1 * J2 := by simp only [Matrix.mul_assoc]
      _ = -(J0 * (J1 * J0) * J2 * J1 * J2) := by
          rw [h20]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = (J0 * J0) * J1 * (J2 * J1) * J2 := by
          rw [h10]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -((J0 * J0) * (J1 * J1) * (J2 * J2)) := by
          rw [h21]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 1 := by rw [h0q, h1q, h2q]; simp
  · calc (J0 * J1 * J2) * J0 = J0 * J1 * (J2 * J0) := by simp only [Matrix.mul_assoc]
      _ = -(J0 * (J1 * J0) * J2) := by
          rw [h20]
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = J0 * (J0 * J1 * J2) := by
          rw [h10]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  · calc (J0 * J1 * J2) * J1 = J0 * J1 * (J2 * J1) := by simp only [Matrix.mul_assoc]
      _ = -(J0 * (J1 * J1) * J2) := by
          rw [h21]
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((J1 * J1) * J0 * J2) := by
          rw [h1q]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]
      _ = J1 * (J0 * J1 * J2) := by
          calc -((J1 * J1) * J0 * J2) = -(J1 * (J1 * J0) * J2) := by simp only [Matrix.mul_assoc]
            _ = J1 * (J0 * J1 * J2) := by
                rw [h10]
                simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  · calc (J0 * J1 * J2) * J2 = J0 * J1 * (J2 * J2) := by simp only [Matrix.mul_assoc]
      _ = (J2 * J2) * J0 * J1 := by
          rw [h2q]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]
      _ = -(J2 * (J0 * J2) * J1) := by
          calc (J2 * J2) * J0 * J1 = J2 * (J2 * J0) * J1 := by simp only [Matrix.mul_assoc]
            _ = -(J2 * (J0 * J2) * J1) := by
                rw [h20]
                simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = J2 * (J0 * J1 * J2) := by
          calc -(J2 * (J0 * J2) * J1) = -(J2 * J0 * (J2 * J1)) := by simp only [Matrix.mul_assoc]
            _ = J2 * (J0 * J1 * J2) := by
                rw [h21]
                simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

lemma prod3_anticomm {A B C D : M8}
    (hAD : A * D = -(D * A)) (hBD : B * D = -(D * B)) (hCD : C * D = -(D * C)) :
    (A * B * C) * D = -(D * (A * B * C)) := by
  calc (A * B * C) * D = A * B * (C * D) := by simp only [Matrix.mul_assoc]
    _ = -(A * (B * D) * C) := by
        rw [hCD]
        simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = (A * D) * B * C := by
        rw [hBD]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = -(D * (A * B * C)) := by
        rw [hAD]
        simp only [Matrix.neg_mul, Matrix.mul_assoc]

lemma fin4_coe_eq_iff (a b : Fin 4) :
    (⟨a.1, by omega⟩ : Fin 8) = ⟨b.1, by omega⟩ ↔ a = b := by
  constructor
  · intro h
    exact Fin.ext (Fin.mk.inj h)
  · intro h
    rw [h]

lemma fin4_add4_eq_iff (a b : Fin 4) :
    (⟨a.1 + 4, by omega⟩ : Fin 8) = ⟨b.1 + 4, by omega⟩ ↔ a = b := by
  constructor
  · intro h
    have h1 : a.1 + 4 = b.1 + 4 := Fin.mk.inj h
    exact Fin.ext (by omega)
  · intro h
    rw [h]

lemma fin4_coe_ne_add4 (a b : Fin 4) :
    (⟨a.1, by omega⟩ : Fin 8) ≠ ⟨b.1 + 4, by omega⟩ := by
  intro h
  have h1 : a.1 = b.1 + 4 := Fin.mk.inj h
  omega

lemma basis_orth_and_J012 {J0 J1 J2 : M8}
    (h0s : J0.transpose = -J0) (h1s : J1.transpose = -J1) (h2s : J2.transpose = -J2)
    (h0q : J0 * J0 = -1) (h1q : J1 * J1 = -1) (h2q : J2 * J2 = -1)
    (h01 : J0 * J1 = -(J1 * J0)) (h02 : J0 * J2 = -(J2 * J0)) (h12 : J1 * J2 = -(J2 * J1))
    {up um : V8} (hup : up ⬝ᵥ up = 1) (hum : um ⬝ᵥ um = 1)
    (hWp : (J0 * J1 * J2) *ᵥ up = up) (hWm : (J0 * J1 * J2) *ᵥ um = -um) :
    let B := mkBasis J0 J1 up um
    B.transpose * B = 1 ∧ B * B.transpose = 1 ∧
      J0 * B = B * Lr 0 ∧ J1 * B = B * Lr 1 ∧ J2 * B = B * Lr 2 := by
  let W := J0 * J1 * J2
  obtain ⟨hWs, -, hWJ0, hWJ1, -⟩ := prod3_props h0s h1s h2s h0q h1q h2q h01 h02 h12
  have h10 : J1 * J0 = -(J0 * J1) := by rw [h01, neg_neg]
  have h20 : J2 * J0 = -(J0 * J2) := by rw [h02, neg_neg]
  have h21 : J2 * J1 = -(J1 * J2) := by rw [h12, neg_neg]
  have commW0 : ∀ v, W *ᵥ (J0 *ᵥ v) = J0 *ᵥ (W *ᵥ v) := fun v => by
    rw [Matrix.mulVec_mulVec, hWJ0, ← Matrix.mulVec_mulVec]
  have commW1 : ∀ v, W *ᵥ (J1 *ᵥ v) = J1 *ᵥ (W *ᵥ v) := fun v => by
    rw [Matrix.mulVec_mulVec, hWJ1, ← Matrix.mulVec_mulVec]
  have eig_p : ∀ a : Fin 4, W *ᵥ qVec J0 J1 up a = qVec J0 J1 up a := by
    intro a
    fin_cases a
    · exact hWp
    · change W *ᵥ (J0 *ᵥ up) = J0 *ᵥ up; rw [commW0, hWp]
    · change W *ᵥ (J1 *ᵥ up) = J1 *ᵥ up; rw [commW1, hWp]
    · change W *ᵥ (J0 *ᵥ (J1 *ᵥ up)) = J0 *ᵥ (J1 *ᵥ up); rw [commW0, commW1, hWp]
  have eig_m : ∀ a : Fin 4, W *ᵥ qVec J0 J1 um a = -(qVec J0 J1 um a) := by
    intro a
    fin_cases a
    · exact hWm
    · change W *ᵥ (J0 *ᵥ um) = -(J0 *ᵥ um); rw [commW0, hWm, Matrix.mulVec_neg]
    · change W *ᵥ (J1 *ᵥ um) = -(J1 *ᵥ um); rw [commW1, hWm, Matrix.mulVec_neg]
    · change W *ᵥ (J0 *ᵥ (J1 *ᵥ um)) = -(J0 *ᵥ (J1 *ᵥ um))
      rw [commW0, commW1, hWm, Matrix.mulVec_neg, Matrix.mulVec_neg]
  have cross_orth : ∀ a b : Fin 4, qVec J0 J1 up a ⬝ᵥ qVec J0 J1 um b = 0 := by
    intro a b
    have e1 := sym_dot hWs (qVec J0 J1 up a) (qVec J0 J1 um b)
    rw [eig_m b, eig_p a, dotProduct_neg, dotProduct_comm (qVec J0 J1 um b)] at e1
    linarith
  have b_eq_p : ∀ a : Fin 4, bVec J0 J1 up um ⟨a.1, by omega⟩ = qVec J0 J1 up a := by
    intro a; fin_cases a <;> rfl
  have b_eq_m : ∀ a : Fin 4, bVec J0 J1 up um ⟨a.1 + 4, by omega⟩ = qVec J0 J1 um a := by
    intro a; fin_cases a <;> rfl
  let B := mkBasis J0 J1 up um
  have hBtB : B.transpose * B = 1 := by
    ext p q
    have hdot : (B.transpose * B) p q = bVec J0 J1 up um p ⬝ᵥ bVec J0 J1 up um q := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B, mkBasis, Matrix.of_apply, dotProduct]
    rw [hdot, Matrix.one_apply]
    have qp := qVec_orthonormal h0s h1s h0q h1q h01 hup
    have qm := qVec_orthonormal h0s h1s h0q h1q h01 hum
    by_cases hp : p.1 < 4 <;> by_cases hq : q.1 < 4
    · let ap : Fin 4 := ⟨p.1, hp⟩
      let aq : Fin 4 := ⟨q.1, hq⟩
      have ep : p = ⟨ap.1, by omega⟩ := Fin.ext rfl
      have eq : q = ⟨aq.1, by omega⟩ := Fin.ext rfl
      rw [ep, eq, b_eq_p, b_eq_p, qp ap aq]
      simp only [fin4_coe_eq_iff ap aq]
    · let ap : Fin 4 := ⟨p.1, hp⟩
      let aq : Fin 4 := ⟨q.1 - 4, by omega⟩
      have ep : p = ⟨ap.1, by omega⟩ := Fin.ext rfl
      have eq : q = ⟨aq.1 + 4, by omega⟩ := Fin.ext (by change q.1 = q.1 - 4 + 4; omega)
      rw [ep, eq, b_eq_p, b_eq_m, cross_orth, if_neg (fin4_coe_ne_add4 ap aq)]
    · let ap : Fin 4 := ⟨p.1 - 4, by omega⟩
      let aq : Fin 4 := ⟨q.1, hq⟩
      have ep : p = ⟨ap.1 + 4, by omega⟩ := Fin.ext (by change p.1 = p.1 - 4 + 4; omega)
      have eq : q = ⟨aq.1, by omega⟩ := Fin.ext rfl
      rw [ep, eq, b_eq_m, b_eq_p, dotProduct_comm, cross_orth,
        if_neg (fin4_coe_ne_add4 aq ap).symm]
    · let ap : Fin 4 := ⟨p.1 - 4, by omega⟩
      let aq : Fin 4 := ⟨q.1 - 4, by omega⟩
      have ep : p = ⟨ap.1 + 4, by omega⟩ := Fin.ext (by change p.1 = p.1 - 4 + 4; omega)
      have eq : q = ⟨aq.1 + 4, by omega⟩ := Fin.ext (by change q.1 = q.1 - 4 + 4; omega)
      rw [ep, eq, b_eq_m, b_eq_m, qm ap aq]
      simp only [fin4_add4_eq_iff ap aq]
  have hBBt : B * B.transpose = 1 := mul_eq_one_comm.1 hBtB
  have col_iff : ∀ (K : M8) (s : Fin 7),
      (∀ j : Fin 8, K *ᵥ bVec J0 J1 up um j = -(sigSign s j : ℝ) • bVec J0 J1 up um (piPerm s j)) →
      K * B = B * Lr s := by
    intro K s hcol
    ext i j
    rw [mul_Lr_apply]
    have hj := congrFun (hcol j) i
    simpa only [Matrix.mul_apply, B, mkBasis, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Pi.smul_apply, smul_eq_mul] using hj
  have hJ2_up : J2 *ᵥ up = -(J0 *ᵥ (J1 *ᵥ up)) := by
    have h1 : J0 *ᵥ (J1 *ᵥ (J2 *ᵥ up)) = up := by
      simpa only [← Matrix.mulVec_mulVec] using hWp
    have h2 := congrArg (fun v => J1 *ᵥ (J0 *ᵥ v)) h1
    change J1 *ᵥ (J0 *ᵥ (J0 *ᵥ (J1 *ᵥ (J2 *ᵥ up)))) = J1 *ᵥ (J0 *ᵥ up) at h2
    rw [sq_mv h0q, Matrix.mulVec_neg, sq_mv h1q, neg_neg, anti_mv h10] at h2
    exact h2
  have hJ2_um : J2 *ᵥ um = J0 *ᵥ (J1 *ᵥ um) := by
    have h1 : J0 *ᵥ (J1 *ᵥ (J2 *ᵥ um)) = -um := by
      simpa only [← Matrix.mulVec_mulVec] using hWm
    have h2 := congrArg (fun v => J1 *ᵥ (J0 *ᵥ v)) h1
    change J1 *ᵥ (J0 *ᵥ (J0 *ᵥ (J1 *ᵥ (J2 *ᵥ um)))) = J1 *ᵥ (J0 *ᵥ (-um)) at h2
    rw [sq_mv h0q, Matrix.mulVec_neg, sq_mv h1q, neg_neg, Matrix.mulVec_neg, Matrix.mulVec_neg,
      anti_mv h10, neg_neg] at h2
    exact h2
  have hJ0B : J0 * B = B * Lr 0 := by
    refine col_iff J0 0 fun j => ?_
    fin_cases j
    · change J0 *ᵥ up = -((-1 : ℤ) : ℝ) • (J0 *ᵥ up); rw [neg_neg_one_smul]
    · change J0 *ᵥ (J0 *ᵥ up) = -((1 : ℤ) : ℝ) • up; rw [neg_pos_one_smul, sq_mv h0q]
    · change J0 *ᵥ (J1 *ᵥ up) = -((-1 : ℤ) : ℝ) • (J0 *ᵥ (J1 *ᵥ up)); rw [neg_neg_one_smul]
    · change J0 *ᵥ (J0 *ᵥ (J1 *ᵥ up)) = -((1 : ℤ) : ℝ) • (J1 *ᵥ up); rw [neg_pos_one_smul, sq_mv h0q]
    · change J0 *ᵥ um = -((-1 : ℤ) : ℝ) • (J0 *ᵥ um); rw [neg_neg_one_smul]
    · change J0 *ᵥ (J0 *ᵥ um) = -((1 : ℤ) : ℝ) • um; rw [neg_pos_one_smul, sq_mv h0q]
    · change J0 *ᵥ (J1 *ᵥ um) = -((-1 : ℤ) : ℝ) • (J0 *ᵥ (J1 *ᵥ um)); rw [neg_neg_one_smul]
    · change J0 *ᵥ (J0 *ᵥ (J1 *ᵥ um)) = -((1 : ℤ) : ℝ) • (J1 *ᵥ um); rw [neg_pos_one_smul, sq_mv h0q]
  have hJ1B : J1 * B = B * Lr 1 := by
    refine col_iff J1 1 fun j => ?_
    fin_cases j
    · change J1 *ᵥ up = -((-1 : ℤ) : ℝ) • (J1 *ᵥ up); rw [neg_neg_one_smul]
    · change J1 *ᵥ (J0 *ᵥ up) = -((1 : ℤ) : ℝ) • (J0 *ᵥ (J1 *ᵥ up)); rw [neg_pos_one_smul, anti_mv h10]
    · change J1 *ᵥ (J1 *ᵥ up) = -((1 : ℤ) : ℝ) • up; rw [neg_pos_one_smul, sq_mv h1q]
    · change J1 *ᵥ (J0 *ᵥ (J1 *ᵥ up)) = -((-1 : ℤ) : ℝ) • (J0 *ᵥ up)
      rw [neg_neg_one_smul, anti_mv h10, sq_mv h1q, Matrix.mulVec_neg, neg_neg]
    · change J1 *ᵥ um = -((-1 : ℤ) : ℝ) • (J1 *ᵥ um); rw [neg_neg_one_smul]
    · change J1 *ᵥ (J0 *ᵥ um) = -((1 : ℤ) : ℝ) • (J0 *ᵥ (J1 *ᵥ um)); rw [neg_pos_one_smul, anti_mv h10]
    · change J1 *ᵥ (J1 *ᵥ um) = -((1 : ℤ) : ℝ) • um; rw [neg_pos_one_smul, sq_mv h1q]
    · change J1 *ᵥ (J0 *ᵥ (J1 *ᵥ um)) = -((-1 : ℤ) : ℝ) • (J0 *ᵥ um)
      rw [neg_neg_one_smul, anti_mv h10, sq_mv h1q, Matrix.mulVec_neg, neg_neg]
  have hJ2_J1_up : J2 *ᵥ (J1 *ᵥ up) = J0 *ᵥ up := by
    rw [anti_mv h21, hJ2_up, Matrix.mulVec_neg, neg_neg, anti_mv h10, sq_mv h1q,
      Matrix.mulVec_neg, neg_neg]
  have hJ2_J1_um : J2 *ᵥ (J1 *ᵥ um) = -(J0 *ᵥ um) := by
    rw [anti_mv h21, hJ2_um, anti_mv h10, neg_neg, sq_mv h1q, Matrix.mulVec_neg]
  have hJ2B : J2 * B = B * Lr 2 := by
    refine col_iff J2 2 fun j => ?_
    fin_cases j
    · change J2 *ᵥ up = -((1 : ℤ) : ℝ) • (J0 *ᵥ (J1 *ᵥ up)); rw [neg_pos_one_smul, hJ2_up]
    · change J2 *ᵥ (J0 *ᵥ up) = -((1 : ℤ) : ℝ) • (J1 *ᵥ up)
      rw [neg_pos_one_smul, anti_mv h20, hJ2_up, Matrix.mulVec_neg, neg_neg, sq_mv h0q]
    · change J2 *ᵥ (J1 *ᵥ up) = -((-1 : ℤ) : ℝ) • (J0 *ᵥ up); rw [neg_neg_one_smul, hJ2_J1_up]
    · change J2 *ᵥ (J0 *ᵥ (J1 *ᵥ up)) = -((-1 : ℤ) : ℝ) • up
      rw [neg_neg_one_smul, anti_mv h20, hJ2_J1_up, sq_mv h0q, neg_neg]
    · change J2 *ᵥ um = -((-1 : ℤ) : ℝ) • (J0 *ᵥ (J1 *ᵥ um)); rw [neg_neg_one_smul, hJ2_um]
    · change J2 *ᵥ (J0 *ᵥ um) = -((-1 : ℤ) : ℝ) • (J1 *ᵥ um)
      rw [neg_neg_one_smul, anti_mv h20, hJ2_um, sq_mv h0q, neg_neg]
    · change J2 *ᵥ (J1 *ᵥ um) = -((1 : ℤ) : ℝ) • (J0 *ᵥ um); rw [neg_pos_one_smul, hJ2_J1_um]
    · change J2 *ᵥ (J0 *ᵥ (J1 *ᵥ um)) = -((1 : ℤ) : ℝ) • um
      rw [neg_pos_one_smul, anti_mv h20, hJ2_J1_um, Matrix.mulVec_neg, neg_neg, sq_mv h0q]
  exact ⟨hBtB, hBBt, hJ0B, hJ1B, hJ2B⟩

lemma basis_J3 {J0 J1 J3 : M8} (h3q : J3 * J3 = -1)
    (h30 : J3 * J0 = -(J0 * J3)) (h31 : J3 * J1 = -(J1 * J3)) (up : V8) :
    J3 * mkBasis J0 J1 up (J3 *ᵥ up) = mkBasis J0 J1 up (J3 *ᵥ up) * Lr 3 := by
  have h3_13 : J3 *ᵥ (J1 *ᵥ (J3 *ᵥ up)) = J1 *ᵥ up := by
    rw [anti_mv h31, sq_mv h3q, Matrix.mulVec_neg, neg_neg]
  ext i j
  rw [mul_Lr_apply]
  have hcol : J3 *ᵥ bVec J0 J1 up (J3 *ᵥ up) j =
      -(sigSign 3 j : ℝ) • bVec J0 J1 up (J3 *ᵥ up) (piPerm 3 j) := by
    fin_cases j
    · change J3 *ᵥ up = -((-1 : ℤ) : ℝ) • (J3 *ᵥ up); rw [neg_neg_one_smul]
    · change J3 *ᵥ (J0 *ᵥ up) = -((1 : ℤ) : ℝ) • (J0 *ᵥ (J3 *ᵥ up)); rw [neg_pos_one_smul, anti_mv h30]
    · change J3 *ᵥ (J1 *ᵥ up) = -((1 : ℤ) : ℝ) • (J1 *ᵥ (J3 *ᵥ up)); rw [neg_pos_one_smul, anti_mv h31]
    · change J3 *ᵥ (J0 *ᵥ (J1 *ᵥ up)) = -((-1 : ℤ) : ℝ) • (J0 *ᵥ (J1 *ᵥ (J3 *ᵥ up)))
      rw [neg_neg_one_smul, anti_mv h30, anti_mv h31, Matrix.mulVec_neg, neg_neg]
    · change J3 *ᵥ (J3 *ᵥ up) = -((1 : ℤ) : ℝ) • up; rw [neg_pos_one_smul, sq_mv h3q]
    · change J3 *ᵥ (J0 *ᵥ (J3 *ᵥ up)) = -((-1 : ℤ) : ℝ) • (J0 *ᵥ up)
      rw [neg_neg_one_smul, anti_mv h30, sq_mv h3q, Matrix.mulVec_neg, neg_neg]
    · change J3 *ᵥ (J1 *ᵥ (J3 *ᵥ up)) = -((-1 : ℤ) : ℝ) • (J1 *ᵥ up); rw [neg_neg_one_smul, h3_13]
    · change J3 *ᵥ (J0 *ᵥ (J1 *ᵥ (J3 *ᵥ up))) = -((1 : ℤ) : ℝ) • (J0 *ᵥ (J1 *ᵥ up))
      rw [neg_pos_one_smul, anti_mv h30, h3_13]
  have hj := congrFun hcol i
  simpa only [Matrix.mul_apply, mkBasis, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Pi.smul_apply, smul_eq_mul] using hj

lemma basis_J4 {J0 J1 J3 J4 : M8}
    (h0q : J0 * J0 = -1) (h3q : J3 * J3 = -1)
    (h40 : J4 * J0 = -(J0 * J4)) (h41 : J4 * J1 = -(J1 * J4)) (h43 : J4 * J3 = -(J3 * J4))
    (h30 : J3 * J0 = -(J0 * J3)) (h10 : J1 * J0 = -(J0 * J1))
    {up : V8} (hJ4_up : J4 *ᵥ up = J0 *ᵥ (J3 *ᵥ up)) :
    J4 * mkBasis J0 J1 up (J3 *ᵥ up) = mkBasis J0 J1 up (J3 *ᵥ up) * Lr 4 := by
  have hJ4_1 : J4 *ᵥ (J1 *ᵥ up) = J0 *ᵥ (J1 *ᵥ (J3 *ᵥ up)) := by
    rw [anti_mv h41, hJ4_up, anti_mv h10, neg_neg]
  have hJ4_um : J4 *ᵥ (J3 *ᵥ up) = -(J0 *ᵥ up) := by
    rw [anti_mv h43, hJ4_up, anti_mv h30, neg_neg, sq_mv h3q, Matrix.mulVec_neg]
  have hJ4_13 : J4 *ᵥ (J1 *ᵥ (J3 *ᵥ up)) = -(J0 *ᵥ (J1 *ᵥ up)) := by
    rw [anti_mv h41, hJ4_um, Matrix.mulVec_neg, neg_neg, anti_mv h10]
  ext i j
  rw [mul_Lr_apply]
  have hcol : J4 *ᵥ bVec J0 J1 up (J3 *ᵥ up) j =
      -(sigSign 4 j : ℝ) • bVec J0 J1 up (J3 *ᵥ up) (piPerm 4 j) := by
    fin_cases j
    · change J4 *ᵥ up = -((-1 : ℤ) : ℝ) • (J0 *ᵥ (J3 *ᵥ up)); rw [neg_neg_one_smul, hJ4_up]
    · change J4 *ᵥ (J0 *ᵥ up) = -((-1 : ℤ) : ℝ) • (J3 *ᵥ up)
      rw [neg_neg_one_smul, anti_mv h40, hJ4_up, sq_mv h0q, neg_neg]
    · change J4 *ᵥ (J1 *ᵥ up) = -((-1 : ℤ) : ℝ) • (J0 *ᵥ (J1 *ᵥ (J3 *ᵥ up))); rw [neg_neg_one_smul, hJ4_1]
    · change J4 *ᵥ (J0 *ᵥ (J1 *ᵥ up)) = -((-1 : ℤ) : ℝ) • (J1 *ᵥ (J3 *ᵥ up))
      rw [neg_neg_one_smul, anti_mv h40, hJ4_1, sq_mv h0q, neg_neg]
    · change J4 *ᵥ (J3 *ᵥ up) = -((1 : ℤ) : ℝ) • (J0 *ᵥ up); rw [neg_pos_one_smul, hJ4_um]
    · change J4 *ᵥ (J0 *ᵥ (J3 *ᵥ up)) = -((1 : ℤ) : ℝ) • up
      rw [neg_pos_one_smul, anti_mv h40, hJ4_um, Matrix.mulVec_neg, neg_neg, sq_mv h0q]
    · change J4 *ᵥ (J1 *ᵥ (J3 *ᵥ up)) = -((1 : ℤ) : ℝ) • (J0 *ᵥ (J1 *ᵥ up)); rw [neg_pos_one_smul, hJ4_13]
    · change J4 *ᵥ (J0 *ᵥ (J1 *ᵥ (J3 *ᵥ up))) = -((1 : ℤ) : ℝ) • (J1 *ᵥ up)
      rw [neg_pos_one_smul, anti_mv h40, hJ4_13, Matrix.mulVec_neg, neg_neg, sq_mv h0q]
  have hj := congrFun hcol i
  simpa only [Matrix.mul_apply, mkBasis, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Pi.smul_apply, smul_eq_mul] using hj

lemma conj_clifford {B : M8} (hBtB : B.transpose * B = 1) (hBBt : B * B.transpose = 1)
    {F : Fin 7 → M8} (hF1 : ∀ s, (F s).transpose = -F s) (hF2 : ∀ s, F s * F s = -1)
    (hF3 : ∀ s t, s ≠ t → F s * F t = -(F t * F s)) :
    let L : Fin 7 → M8 := fun s => B * F s * B.transpose
    (∀ s, (L s).transpose = -L s) ∧ (∀ s, L s * L s = -1) ∧
      (∀ s t, s ≠ t → L s * L t = -(L t * L s)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hF1 s,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · intro s
    calc (B * F s * B.transpose) * (B * F s * B.transpose)
        = B * (F s * (B.transpose * B) * F s) * B.transpose := by simp only [Matrix.mul_assoc]
      _ = B * (F s * F s) * B.transpose := by rw [hBtB, Matrix.mul_one]
      _ = -1 := by rw [hF2 s, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hBBt]
  · intro s t hst
    calc (B * F s * B.transpose) * (B * F t * B.transpose)
        = B * (F s * (B.transpose * B) * F t) * B.transpose := by simp only [Matrix.mul_assoc]
      _ = B * (F s * F t) * B.transpose := by rw [hBtB, Matrix.mul_one]
      _ = -(B * (F t * F s) * B.transpose) := by
          rw [hF3 s t hst, Matrix.mul_neg, Matrix.neg_mul]
      _ = -(B * (F t * (B.transpose * B) * F s) * B.transpose) := by rw [hBtB, Matrix.mul_one]
      _ = -((B * F t * B.transpose) * (B * F s * B.transpose)) := by
          simp only [Matrix.mul_assoc]

lemma conj_recover {B K F : M8} (hBBt : B * B.transpose = 1) (hKB : K * B = B * F) :
    B * F * B.transpose = K := by
  rw [← hKB, Matrix.mul_assoc, hBBt, Matrix.mul_one]

lemma one_ne_zero_M8 : (1 : M8) ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.one_apply_eq, Matrix.zero_apply] at h00
  exact one_ne_zero h00

lemma one_add_W_ne_zero_of_anti {W K : M8} (hKq : K * K = -1) (hWK : W * K = -(K * W)) :
    1 + W ≠ 0 := by
  intro h0
  have h2K : (1 + W) * K + K * (1 + W) = (2 : ℝ) • K := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hWK]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h0, Matrix.zero_mul, Matrix.mul_zero, add_zero] at h2K
  have hK0 : K = 0 := by
    ext i j
    have := congrFun (congrFun h2K i) j
    simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    linarith
  rw [hK0, Matrix.zero_mul] at hKq
  exact one_ne_zero_M8 (neg_eq_zero.1 hKq.symm)

lemma emb_inj {k : ℕ} (hk : k ≤ 7) :
    Function.Injective (fun s : Fin k => (⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ : Fin 7)) := by
  intro s t h
  exact Fin.ext (Fin.mk.inj h)

lemma sub_ne {k m : ℕ} (hm : k ≤ m) {s t : Fin k} (hst : s ≠ t) :
    (⟨s.1, Nat.lt_of_lt_of_le s.2 hm⟩ : Fin m) ≠ ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩ := by
  intro he
  exact hst (Fin.ext (Fin.mk.inj he))


lemma conj_five_basis (J : Fin 5 → M8)
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) :
    ∃ B : M8, B.transpose * B = 1 ∧ B * B.transpose = 1 ∧
      ∀ s : Fin 5, J s * B = B * Lr ⟨s.1, by omega⟩ := by
  let W := J 0 * J 1 * J 2
  obtain ⟨-, hWW, -, hWJ1, hWJ2⟩ := prod3_props (hJ1 0) (hJ1 1) (hJ1 2) (hJ2 0) (hJ2 1) (hJ2 2)
    (hJ3 0 1 (by decide)) (hJ3 0 2 (by decide)) (hJ3 1 2 (by decide))
  have hWW' : W * W = 1 := hWW
  have hWJ1' : W * J 1 = J 1 * W := hWJ1
  have hWJ2' : W * J 2 = J 2 * W := hWJ2
  have hWJ3 : W * J 3 = -(J 3 * W) :=
    prod3_anticomm (hJ3 0 3 (by decide)) (hJ3 1 3 (by decide)) (hJ3 2 3 (by decide))
  have hWJ4 : W * J 4 = -(J 4 * W) :=
    prod3_anticomm (hJ3 0 4 (by decide)) (hJ3 1 4 (by decide)) (hJ3 2 4 (by decide))
  have h1W_ne : 1 + W ≠ 0 := one_add_W_ne_zero_of_anti (hJ2 3) hWJ3
  let U := J 1 * J 2 * J 3
  obtain ⟨-, hUU, hUJ1, -, -⟩ := prod3_props (hJ1 1) (hJ1 2) (hJ1 3) (hJ2 1) (hJ2 2) (hJ2 3)
    (hJ3 1 2 (by decide)) (hJ3 1 3 (by decide)) (hJ3 2 3 (by decide))
  have hUJ4 : U * J 4 = -(J 4 * U) :=
    prod3_anticomm (hJ3 1 4 (by decide)) (hJ3 2 4 (by decide)) (hJ3 3 4 (by decide))
  let T := U * J 4
  have hTT : T * T = 1 := by
    calc (U * J 4) * (U * J 4) = U * (J 4 * U) * J 4 := by simp only [Matrix.mul_assoc]
      _ = -((U * U) * (J 4 * J 4)) := by
          have h4U : J 4 * U = -(U * J 4) := by rw [hUJ4, neg_neg]
          rw [h4U]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUU, hJ2 4]; simp
  have hJ1T : J 1 * T = -(T * J 1) := by
    have hJ1U : J 1 * U = U * J 1 := hUJ1.symm
    calc J 1 * (U * J 4) = (J 1 * U) * J 4 := by simp only [Matrix.mul_assoc]
      _ = U * (J 1 * J 4) := by rw [hJ1U, Matrix.mul_assoc]
      _ = -((U * J 4) * J 1) := by
          rw [hJ3 1 4 (by decide)]
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
  have hWT : W * T = T * W := by
    change W * ((J 1 * J 2 * J 3) * J 4) = ((J 1 * J 2 * J 3) * J 4) * W
    calc W * ((J 1 * J 2 * J 3) * J 4)
        = (W * J 1) * (J 2 * J 3 * J 4) := by simp only [Matrix.mul_assoc]
      _ = J 1 * ((W * J 2) * (J 3 * J 4)) := by rw [hWJ1']; simp only [Matrix.mul_assoc]
      _ = J 1 * J 2 * ((W * J 3) * J 4) := by rw [hWJ2']; simp only [Matrix.mul_assoc]
      _ = -(J 1 * J 2 * J 3 * (W * J 4)) := by
          rw [hWJ3]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = ((J 1 * J 2 * J 3) * J 4) * W := by
          rw [hWJ4]
          simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  let P := (1 + W) * (1 + T)
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hJ1_comm_W : J 1 * (1 + W) = (1 + W) * J 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hWJ1']
    have hJ1_T_J1 : J 1 * (1 + T) * J 1 = -(1 - T) := by
      calc J 1 * (1 + T) * J 1 = J 1 * J 1 + (J 1 * T) * J 1 := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = J 1 * J 1 - T * (J 1 * J 1) := by
            rw [hJ1T, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
        _ = -(1 - T) := by
            rw [hJ2 1, Matrix.mul_neg, Matrix.mul_one]
            ext a b
            simp only [Matrix.sub_apply, Matrix.neg_apply]
            ring
    have hId : P - J 1 * P * J 1 = (2 : ℝ) • (1 + W) := by
      have e1 : J 1 * P * J 1 = -((1 + W) * (1 - T)) := by
        calc J 1 * ((1 + W) * (1 + T)) * J 1
            = (J 1 * (1 + W)) * ((1 + T) * J 1) := by simp only [Matrix.mul_assoc]
          _ = (1 + W) * (J 1 * (1 + T) * J 1) := by
              rw [hJ1_comm_W]
              simp only [Matrix.mul_assoc]
          _ = -((1 + W) * (1 - T)) := by rw [hJ1_T_J1, Matrix.mul_neg]
      have h2T : (1 + T) + (1 - T) = (2 : ℝ) • (1 : M8) := by
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [e1, sub_neg_eq_add]
      change (1 + W) * (1 + T) + (1 + W) * (1 - T) = (2 : ℝ) • (1 + W)
      rw [← Matrix.mul_add, h2T, Matrix.mul_smul, Matrix.mul_one]
    rw [hP0, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hId
    have h1W0 : 1 + W = 0 := by
      ext a b
      have := congrFun (congrFun hId a) b
      simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
      linarith
    exact h1W_ne h1W0
  obtain ⟨up, hup, hup_mul⟩ := exists_unit_of_mul hP_ne
  have hWp : W *ᵥ up = up := (hup_mul W).1 (by
    have h1W : W * (1 + W) = 1 + W := by
      rw [Matrix.mul_add, Matrix.mul_one, hWW', add_comm]
    calc W * ((1 + W) * (1 + T)) = (W * (1 + W)) * (1 + T) := by simp only [Matrix.mul_assoc]
      _ = (1 + W) * (1 + T) := by rw [h1W])
  have hTp : T *ᵥ up = up := (hup_mul T).1 (by
    calc T * ((1 + W) * (1 + T)) = (T * (1 + W)) * (1 + T) := by simp only [Matrix.mul_assoc]
      _ = ((1 + W) * T) * (1 + T) := by
          have e : T * (1 + W) = (1 + W) * T := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hWT]
          rw [e]
      _ = (1 + W) * (T * (1 + T)) := by simp only [Matrix.mul_assoc]
      _ = (1 + W) * (1 + T) := by rw [Matrix.mul_add, Matrix.mul_one, hTT, add_comm T 1])
  have hum : (J 3 *ᵥ up) ⬝ᵥ (J 3 *ᵥ up) = 1 := by
    rw [iso_dot (hJ1 3) (hJ2 3), hup]
  have hWm : W *ᵥ (J 3 *ᵥ up) = -(J 3 *ᵥ up) := by
    rw [anti_mv hWJ3, hWp]
  obtain ⟨hBtB, hBBt, h0B, h1B, h2B⟩ := basis_orth_and_J012 (hJ1 0) (hJ1 1) (hJ1 2)
    (hJ2 0) (hJ2 1) (hJ2 2) (hJ3 0 1 (by decide)) (hJ3 0 2 (by decide)) (hJ3 1 2 (by decide))
    hup hum hWp hWm
  let B := mkBasis (J 0) (J 1) up (J 3 *ᵥ up)
  have h3B : J 3 * B = B * Lr 3 :=
    basis_J3 (hJ2 3) (hJ3 3 0 (by decide)) (hJ3 3 1 (by decide)) up
  have hJ2_up : J 2 *ᵥ up = -(J 0 *ᵥ (J 1 *ᵥ up)) := by
    have h1 : J 0 *ᵥ (J 1 *ᵥ (J 2 *ᵥ up)) = up := by
      simpa only [W, ← Matrix.mulVec_mulVec] using hWp
    have h2 := congrArg (fun v => J 1 *ᵥ (J 0 *ᵥ v)) h1
    change J 1 *ᵥ (J 0 *ᵥ (J 0 *ᵥ (J 1 *ᵥ (J 2 *ᵥ up)))) = J 1 *ᵥ (J 0 *ᵥ up) at h2
    rw [sq_mv (hJ2 0), Matrix.mulVec_neg, sq_mv (hJ2 1), neg_neg,
      anti_mv (hJ3 1 0 (by decide))] at h2
    exact h2
  have hJ4_up : J 4 *ᵥ up = J 0 *ᵥ (J 3 *ᵥ up) := by
    have h1 : J 1 *ᵥ (J 2 *ᵥ (J 3 *ᵥ (J 4 *ᵥ up))) = up := by
      simpa only [T, U, ← Matrix.mulVec_mulVec] using hTp
    have h2 := congrArg (fun v => -(J 3 *ᵥ (J 2 *ᵥ (J 1 *ᵥ v)))) h1
    change -(J 3 *ᵥ (J 2 *ᵥ (J 1 *ᵥ (J 1 *ᵥ (J 2 *ᵥ (J 3 *ᵥ (J 4 *ᵥ up))))))) =
      -(J 3 *ᵥ (J 2 *ᵥ (J 1 *ᵥ up))) at h2
    rw [sq_mv (hJ2 1), Matrix.mulVec_neg, sq_mv (hJ2 2), neg_neg, sq_mv (hJ2 3), neg_neg] at h2
    calc J 4 *ᵥ up = -(J 3 *ᵥ (J 2 *ᵥ (J 1 *ᵥ up))) := h2
      _ = J 3 *ᵥ (J 1 *ᵥ (J 2 *ᵥ up)) := by
          rw [anti_mv (hJ3 2 1 (by decide)), Matrix.mulVec_neg, neg_neg]
      _ = -(J 3 *ᵥ (J 1 *ᵥ (J 0 *ᵥ (J 1 *ᵥ up)))) := by
          rw [hJ2_up, Matrix.mulVec_neg, Matrix.mulVec_neg]
      _ = J 3 *ᵥ (J 0 *ᵥ (J 1 *ᵥ (J 1 *ᵥ up))) := by
          rw [anti_mv (hJ3 1 0 (by decide)), Matrix.mulVec_neg, neg_neg]
      _ = -(J 3 *ᵥ (J 0 *ᵥ up)) := by
          rw [sq_mv (hJ2 1), Matrix.mulVec_neg, Matrix.mulVec_neg]
      _ = J 0 *ᵥ (J 3 *ᵥ up) := by
          rw [anti_mv (hJ3 3 0 (by decide)), neg_neg]
  have h4B : J 4 * B = B * Lr 4 :=
    basis_J4 (hJ2 0) (hJ2 3) (hJ3 4 0 (by decide)) (hJ3 4 1 (by decide))
      (hJ3 4 3 (by decide)) (hJ3 3 0 (by decide)) (hJ3 1 0 (by decide)) hJ4_up
  refine ⟨B, hBtB, hBBt, fun s => ?_⟩
  fin_cases s
  · exact h0B
  · exact h1B
  · exact h2B
  · exact h3B
  · exact h4B

lemma pull_back_Lr {B K : M8} {s : Fin 5} (hBtB : B.transpose * B = 1)
    (hBBt : B * B.transpose = 1) {Js : M8} (hJsB : Js * B = B * Lr ⟨s.1, by omega⟩)
    (hanti : K * Js = -(Js * K)) :
    (B.transpose * K * B) * Lr ⟨s.1, by omega⟩ = -(Lr ⟨s.1, by omega⟩ * (B.transpose * K * B)) := by
  have hBs : B.transpose * Js * B = Lr ⟨s.1, by omega⟩ := by
    calc B.transpose * Js * B = B.transpose * (Js * B) := by simp only [Matrix.mul_assoc]
      _ = (B.transpose * B) * Lr ⟨s.1, by omega⟩ := by rw [hJsB, Matrix.mul_assoc]
      _ = Lr ⟨s.1, by omega⟩ := by rw [hBtB, Matrix.one_mul]
  rw [← hBs]
  calc (B.transpose * K * B) * (B.transpose * Js * B)
      = B.transpose * K * (B * B.transpose) * Js * B := by simp only [Matrix.mul_assoc]
    _ = B.transpose * (K * Js) * B := by rw [hBBt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = -(B.transpose * (Js * K) * B) := by rw [hanti, Matrix.mul_neg, Matrix.neg_mul]
    _ = -(B.transpose * Js * (B * B.transpose) * K * B) := by
        rw [hBBt, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = -((B.transpose * Js * B) * (B.transpose * K * B)) := by simp only [Matrix.mul_assoc]

lemma pull_back_sq {B K : M8} (hBtB : B.transpose * B = 1) (hBBt : B * B.transpose = 1)
    (hKq : K * K = -1) :
    (B.transpose * K * B) * (B.transpose * K * B) = -1 := by
  calc (B.transpose * K * B) * (B.transpose * K * B)
      = B.transpose * K * (B * B.transpose) * K * B := by simp only [Matrix.mul_assoc]
    _ = B.transpose * (K * K) * B := by rw [hBBt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = -1 := by rw [hKq, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hBtB]

lemma pull_back_anti {B K1 K2 : M8} (hBBt : B * B.transpose = 1)
    (h12 : K1 * K2 = -(K2 * K1)) :
    (B.transpose * K1 * B) * (B.transpose * K2 * B) =
      -((B.transpose * K2 * B) * (B.transpose * K1 * B)) := by
  calc (B.transpose * K1 * B) * (B.transpose * K2 * B)
      = B.transpose * K1 * (B * B.transpose) * K2 * B := by simp only [Matrix.mul_assoc]
    _ = B.transpose * (K1 * K2) * B := by rw [hBBt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = -(B.transpose * (K2 * K1) * B) := by rw [h12, Matrix.mul_neg, Matrix.neg_mul]
    _ = -(B.transpose * K2 * (B * B.transpose) * K1 * B) := by
        rw [hBBt, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = -((B.transpose * K2 * B) * (B.transpose * K1 * B)) := by simp only [Matrix.mul_assoc]


section SpinorRot56

lemma exists_half_angle {u v : ℝ} (huv : u * u + v * v = 1) :
    ∃ α β : ℝ, α * α + β * β = 1 ∧ α * α - β * β = u ∧ 2 * α * β = v := by
  by_cases h1 : 1 + u = 0
  · have hu : u = -1 := by linarith
    have hv2 : v * v = 0 := by
      have : (-1 : ℝ) * (-1) + v * v = 1 := by rw [← hu]; exact huv
      linarith
    have hv : v = 0 := mul_self_eq_zero.1 hv2
    exact ⟨0, 1, by norm_num, by linarith, by linarith⟩
  · have hsum : 2 * (1 + u) = (u + 1) * (u + 1) + v * v := by
      calc 2 * (1 + u) = 2 * u + 1 + 1 := by ring
        _ = 2 * u + 1 + (u * u + v * v) := by rw [← huv]
        _ = (u + 1) * (u + 1) + v * v := by ring
    have hnn : 0 ≤ 2 * (1 + u) := by
      rw [hsum]
      exact add_nonneg (mul_self_nonneg (u + 1)) (mul_self_nonneg v)
    have hpos : 0 < (1 + u) / 2 := by
      have hge : 0 ≤ 1 + u := by linarith
      have hgt : 0 < 1 + u := lt_of_le_of_ne hge (Ne.symm h1)
      linarith
    let α : ℝ := Real.sqrt ((1 + u) / 2)
    have hα_pos : 0 < α := Real.sqrt_pos.2 hpos
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hα2 : α * α = (1 + u) / 2 := Real.mul_self_sqrt hpos.le
    let β : ℝ := v / (2 * α)
    have h2αβ : 2 * α * β = v := by
      dsimp only [β]
      exact mul_div_cancel₀ v (mul_ne_zero two_ne_zero hα_ne)
    have hβ_rel : (1 + u) * (2 * (β * β) - (1 - u)) = 0 := by
      calc (1 + u) * (2 * (β * β) - (1 - u))
          = 4 * ((1 + u) / 2) * (β * β) - (1 - u * u) := by ring
        _ = 4 * (α * α) * (β * β) - (1 - u * u) := by rw [hα2]
        _ = (2 * α * β) * (2 * α * β) - (1 - u * u) := by ring
        _ = v * v - (1 - u * u) := by rw [h2αβ]
        _ = 0 := by linear_combination huv
    have hβ2 : β * β = (1 - u) / 2 := by
      have h0 : 2 * (β * β) - (1 - u) = 0 := (mul_eq_zero.1 hβ_rel).resolve_left h1
      linarith
    exact ⟨α, β, by linarith, by linarith, h2αβ⟩

noncomputable def K56 : M8 := Lr 5 * Lr 6

lemma K56_skew : K56.transpose = -K56 := by
  dsimp only [K56]
  rw [Matrix.transpose_mul, Lr_skew, Lr_skew, neg_mul_neg, Lr_anti 6 5 (by decide)]

lemma K56_sq : K56 * K56 = -1 := by
  dsimp only [K56]
  have h65 : Lr 6 * Lr 5 = -(Lr 5 * Lr 6) := Lr_anti 6 5 (by decide)
  calc (Lr 5 * Lr 6) * (Lr 5 * Lr 6)
      = Lr 5 * (Lr 6 * Lr 5) * Lr 6 := by simp only [Matrix.mul_assoc]
    _ = -((Lr 5 * Lr 5) * (Lr 6 * Lr 6)) := by
        rw [h65]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -1 := by rw [Lr_sq, Lr_sq]; simp

lemma K56_Lr5 : K56 * Lr 5 = Lr 6 := by
  dsimp only [K56]
  rw [Matrix.mul_assoc, Lr_anti 6 5 (by decide), Matrix.mul_neg, ← Matrix.mul_assoc,
    Lr_sq, Matrix.neg_mul, Matrix.one_mul, neg_neg]

lemma Lr5_K56 : Lr 5 * K56 = -Lr 6 := by
  dsimp only [K56]
  rw [← Matrix.mul_assoc, Lr_sq, Matrix.neg_mul, Matrix.one_mul]

lemma Lr6_K56 : Lr 6 * K56 = Lr 5 := by
  dsimp only [K56]
  rw [← Matrix.mul_assoc, Lr_anti 6 5 (by decide), Matrix.neg_mul, Matrix.mul_assoc,
    Lr_sq, Matrix.mul_neg, Matrix.mul_one, neg_neg]

lemma K56_comm {s : Fin 7} (hs5 : s ≠ 5) (hs6 : s ≠ 6) : Lr s * K56 = K56 * Lr s := by
  dsimp only [K56]
  calc Lr s * (Lr 5 * Lr 6)
      = (Lr s * Lr 5) * Lr 6 := by simp only [Matrix.mul_assoc]
    _ = -(Lr 5 * (Lr s * Lr 6)) := by
        rw [Lr_anti s 5 hs5]
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = (Lr 5 * Lr 6) * Lr s := by
        rw [Lr_anti s 6 hs6]
        simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

noncomputable def rot56 (α β : ℝ) : M8 := α • (1 : M8) + β • K56

lemma rot56_transpose (α β : ℝ) : (rot56 α β).transpose = α • (1 : M8) - β • K56 := by
  simp only [rot56, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    K56_skew, smul_neg, sub_eq_add_neg]

lemma rot56_orth {α β : ℝ} (h : α * α + β * β = 1) :
    (rot56 α β).transpose * rot56 α β = 1 ∧ rot56 α β * (rot56 α β).transpose = 1 := by
  have h1 : (rot56 α β).transpose * rot56 α β = 1 := by
    rw [rot56_transpose, rot56]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, K56_sq, smul_neg]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq]
      linarith
    · simp only [Matrix.one_apply_ne hij]
      ring
  exact ⟨h1, mul_eq_one_comm.1 h1⟩

lemma rot56_fix {α β : ℝ} (h : α * α + β * β = 1) {s : Fin 7} (hs5 : s ≠ 5) (hs6 : s ≠ 6) :
    (rot56 α β).transpose * Lr s * rot56 α β = Lr s := by
  have hcomm : Lr s * rot56 α β = rot56 α β * Lr s := by
    simp only [rot56, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, K56_comm hs5 hs6]
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, (rot56_orth h).1, Matrix.one_mul]

lemma rot56_Lr5 (α β : ℝ) :
    rot56 α β * Lr 5 * (rot56 α β).transpose =
      (α * α - β * β) • Lr 5 + (2 * α * β) • Lr 6 := by
  rw [rot56_transpose, rot56]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, K56_Lr5, Lr5_K56, Lr6_K56, smul_neg]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul]
  ring

lemma exists_orth_Lr (J : Fin 7 → M8)
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) :
    ∃ U : M8, U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      ∀ s : Fin 7, U.transpose * J s * U = Lr s ∨ U.transpose * J s * U = -Lr s := by
  let J5 : Fin 5 → M8 := fun s => J ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩
  obtain ⟨B, hBtB, hBBt, hJB⟩ := conj_five_basis J5
    (fun s => hJ1 ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩)
    (fun s => hJ2 ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩)
    (fun s t h => hJ3 _ _ (sub_ne (by omega) h))
  have hBtJB : ∀ s : Fin 5, B.transpose * J5 s * B = Lr ⟨s.1, by omega⟩ := by
    intro s
    calc B.transpose * J5 s * B = B.transpose * (J5 s * B) := by simp only [Matrix.mul_assoc]
      _ = (B.transpose * B) * Lr ⟨s.1, by omega⟩ := by rw [hJB s, Matrix.mul_assoc]
      _ = Lr ⟨s.1, by omega⟩ := by rw [hBtB, Matrix.one_mul]
  let X5 : M8 := B.transpose * J 5 * B
  have hX5_eq : X5 = (-X5 0 6) • Lr 5 + (X5 0 7) • Lr 6 :=
    anticomm_five
      (pull_back_Lr (s := 0) hBtB hBBt (hJB 0) (hJ3 5 0 (by decide)))
      (pull_back_Lr (s := 1) hBtB hBBt (hJB 1) (hJ3 5 1 (by decide)))
      (pull_back_Lr (s := 2) hBtB hBBt (hJB 2) (hJ3 5 2 (by decide)))
      (pull_back_Lr (s := 3) hBtB hBBt (hJB 3) (hJ3 5 3 (by decide)))
      (pull_back_Lr (s := 4) hBtB hBBt (hJB 4) (hJ3 5 4 (by decide)))
  let u5 : ℝ := -X5 0 6
  let v5 : ℝ := X5 0 7
  have hX5_sq : X5 * X5 = -1 := pull_back_sq hBtB hBBt (hJ2 5)
  rw [hX5_eq] at hX5_sq
  have hu5 : u5 * u5 + v5 * v5 = 1 := plane56_norm_of_sq hX5_sq
  obtain ⟨α, β, hαβ, hu_eq, hv_eq⟩ := exists_half_angle hu5
  let R : M8 := rot56 α β
  obtain ⟨hRtR, _⟩ := rot56_orth hαβ
  let U : M8 := B * R
  have hUtU : U.transpose * U = 1 := by
    calc (B * R).transpose * (B * R)
        = R.transpose * (B.transpose * B) * R := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hBtB, Matrix.mul_one, hRtR]
  have hUUt : U * U.transpose = 1 := mul_eq_one_comm.1 hUtU
  have hU_apply : ∀ M : M8, U.transpose * M * U = R.transpose * (B.transpose * M * B) * R := by
    intro M
    simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
  have hBtJ0 : B.transpose * J 0 * B = Lr 0 := hBtJB 0
  have hBtJ1 : B.transpose * J 1 * B = Lr 1 := hBtJB 1
  have hBtJ2 : B.transpose * J 2 * B = Lr 2 := hBtJB 2
  have hBtJ3 : B.transpose * J 3 * B = Lr 3 := hBtJB 3
  have hBtJ4 : B.transpose * J 4 * B = Lr 4 := hBtJB 4
  have hU0 : U.transpose * J 0 * U = Lr 0 := by
    rw [hU_apply, hBtJ0]; exact rot56_fix hαβ (by decide) (by decide)
  have hU1 : U.transpose * J 1 * U = Lr 1 := by
    rw [hU_apply, hBtJ1]; exact rot56_fix hαβ (by decide) (by decide)
  have hU2 : U.transpose * J 2 * U = Lr 2 := by
    rw [hU_apply, hBtJ2]; exact rot56_fix hαβ (by decide) (by decide)
  have hU3 : U.transpose * J 3 * U = Lr 3 := by
    rw [hU_apply, hBtJ3]; exact rot56_fix hαβ (by decide) (by decide)
  have hU4 : U.transpose * J 4 * U = Lr 4 := by
    rw [hU_apply, hBtJ4]; exact rot56_fix hαβ (by decide) (by decide)
  have hU5 : U.transpose * J 5 * U = Lr 5 := by
    rw [hU_apply]
    change R.transpose * X5 * R = Lr 5
    have hRLR : R * Lr 5 * R.transpose = X5 := by
      rw [hX5_eq]
      change rot56 α β * Lr 5 * (rot56 α β).transpose = u5 • Lr 5 + v5 • Lr 6
      rw [rot56_Lr5, hu_eq, hv_eq]
    rw [← hRLR]
    calc R.transpose * (R * Lr 5 * R.transpose) * R
        = (R.transpose * R) * Lr 5 * (R.transpose * R) := by simp only [Matrix.mul_assoc]
      _ = Lr 5 := by rw [hRtR, Matrix.one_mul, Matrix.mul_one]
  let Y6 : M8 := U.transpose * J 6 * U
  have hY6_anti : ∀ s : Fin 7, U.transpose * J s * U = Lr s → s ≠ 6 → Y6 * Lr s = -(Lr s * Y6) := by
    intro s hs hne
    rw [← hs]
    exact pull_back_anti hUUt (hJ3 6 s hne.symm)
  have hY6_eq : Y6 = (-Y6 0 6) • Lr 5 + (Y6 0 7) • Lr 6 :=
    anticomm_five
      (hY6_anti 0 hU0 (by decide))
      (hY6_anti 1 hU1 (by decide))
      (hY6_anti 2 hU2 (by decide))
      (hY6_anti 3 hU3 (by decide))
      (hY6_anti 4 hU4 (by decide))
  let u6 : ℝ := -Y6 0 6
  let v6 : ℝ := Y6 0 7
  have hY6_5 : (u6 • Lr 5 + v6 • Lr 6) * ((1 : ℝ) • Lr 5 + (0 : ℝ) • Lr 6) =
      -(((1 : ℝ) • Lr 5 + (0 : ℝ) • Lr 6) * (u6 • Lr 5 + v6 • Lr 6)) := by
    have e5 : (1 : ℝ) • Lr 5 + (0 : ℝ) • Lr 6 = Lr 5 := by simp
    rw [e5, ← hY6_eq]
    exact hY6_anti 5 hU5 (by decide)
  have hu6_orth : u6 * 1 + v6 * 0 = 0 := plane56_orth_of_anti hY6_5
  have hu6 : u6 = 0 := by linarith
  have hY6_sq : Y6 * Y6 = -1 := pull_back_sq hUtU hUUt (hJ2 6)
  rw [hY6_eq] at hY6_sq
  have hv6_norm : u6 * u6 + v6 * v6 = 1 := plane56_norm_of_sq hY6_sq
  have hv6_sq : v6 * v6 = 1 := by rw [hu6] at hv6_norm; linarith
  have hv6_pm : v6 = 1 ∨ v6 = -1 := by
    have hfac : (v6 - 1) * (v6 + 1) = 0 := by linear_combination hv6_sq
    rcases mul_eq_zero.1 hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hU6 : U.transpose * J 6 * U = Lr 6 ∨ U.transpose * J 6 * U = -Lr 6 := by
    change Y6 = Lr 6 ∨ Y6 = -Lr 6
    rcases hv6_pm with hv1 | hvm1
    · refine Or.inl ?_
      rw [hY6_eq]
      change u6 • Lr 5 + v6 • Lr 6 = Lr 6
      rw [hu6, hv1]
      simp
    · refine Or.inr ?_
      rw [hY6_eq]
      change u6 • Lr 5 + v6 • Lr 6 = -Lr 6
      rw [hu6, hvm1]
      simp
  refine ⟨U, hUtU, hUUt, fun s => ?_⟩
  fin_cases s
  · exact Or.inl hU0
  · exact Or.inl hU1
  · exact Or.inl hU2
  · exact Or.inl hU3
  · exact Or.inl hU4
  · exact Or.inl hU5
  · exact hU6

end SpinorRot56

section IntegerBasisAndCerts

def ibeq : ℤ → ℤ → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

lemma ibeq_eq_true {a b : ℤ} (h : ibeq a b = true) : a = b := by
  cases a <;> cases b <;> simp [ibeq] at h
  · exact congrArg Int.ofNat h
  · exact congrArg Int.negSucc h

def isum : List ℤ → ℤ
  | [] => Int.ofNat 0
  | x :: xs => Int.add x (isum xs)

lemma isum_eq : ∀ L : List ℤ, isum L = L.sum
  | [] => rfl
  | hd :: tl => by
    change hd + isum tl = (hd :: tl).sum
    rw [List.sum_cons, isum_eq tl]

lemma nat_beq_false {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact False.elim (h (Nat.eq_of_beq_eq_true hb))

lemma cond_beq_fin {n : ℕ} (x y : Fin n) (z : ℤ) :
    cond (Nat.beq x.1 y.1) z 0 = if x = y then z else 0 := by
  by_cases h : x = y
  · subst h
    rw [Nat.beq_refl]
    simp
  · rw [nat_beq_false (fun hv => h (Fin.ext hv))]
    simp [h]

lemma cond_and_beq_fin {n m : ℕ} (u i : Fin n) (v j : Fin m) (z : ℤ) :
    cond (Bool.and (Nat.beq u.1 i.1) (Nat.beq v.1 j.1)) z 0 =
      if u = i ∧ v = j then z else 0 := by
  by_cases hu : u = i <;> by_cases hv : v = j
  · subst hu; subst hv
    rw [Nat.beq_refl, Nat.beq_refl]
    simp
  · rw [nat_beq_false (fun h => hv (Fin.ext h))]
    simp [hv]
  · rw [nat_beq_false (fun h => hu (Fin.ext h))]
    simp [hu]
  · rw [nat_beq_false (fun h => hu (Fin.ext h))]
    simp [hu]

lemma finRange_map_val : ∀ n : ℕ, (List.finRange n).map Fin.val = List.range n
  | 0 => rfl
  | n + 1 => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.map_cons, List.map_map,
      ← finRange_map_val n, List.map_map]
    rfl

lemma rangeSum_eq {n : ℕ} (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  rw [← finRange_map_val n, List.map_map, Fin.sum_univ_def]
  rfl

lemma of_rangeAll {n : ℕ} {p : ℕ → Bool} (h : (List.range n).all p = true) (x : Fin n) :
    p x.1 = true := by
  rw [← finRange_map_val n, List.all_map] at h
  exact List.all_eq_true.1 h x (List.mem_finRange x)

def piPermN (s i : ℕ) : ℕ := Nat.xor i (Nat.add s 1)

def sigMask (s : ℕ) : ℕ :=
  match s with
  | 0 => 170
  | 1 => 102
  | 2 => 195
  | 3 => 150
  | 4 => 240
  | 5 => 90
  | 6 => 51
  | _ => 0

def sigSignN (s i : ℕ) : ℤ :=
  cond (Nat.beq (Nat.land (Nat.shiftRight (sigMask s) i) 1) 1) (Int.ofNat 1) (Int.negSucc 0)

private theorem perm_sign_ok :
    ∀ s : Fin 7, ∀ i : Fin 8,
      (piPerm s i).1 = piPermN s.1 i.1 ∧ sigSign s i = sigSignN s.1 i.1 := by
  decide +kernel

lemma piPerm_val (s : Fin 7) (i : Fin 8) : (piPerm s i).1 = piPermN s.1 i.1 :=
  (perm_sign_ok s i).1

lemma sigSign_eq_N (s : Fin 7) (i : Fin 8) : sigSign s i = sigSignN s.1 i.1 :=
  (perm_sign_ok s i).2

def pair21Fst (p : ℕ) : ℕ :=
  match p with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 4
  | 19 => 4
  | 20 => 5
  | _ => 0

def pair21Snd (p : ℕ) : ℕ :=
  match p with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | 9 => 5
  | 10 => 6
  | 11 => 3
  | 12 => 4
  | 13 => 5
  | 14 => 6
  | 15 => 4
  | 16 => 5
  | 17 => 6
  | 18 => 5
  | 19 => 6
  | 20 => 6
  | _ => 0

def bXorN (a : ℕ) : ℕ :=
  match a with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 3
  | 8 => 2
  | 9 => 5
  | 10 => 4
  | 11 => 7
  | 12 => 6
  | 13 => 1
  | 14 => 6
  | 15 => 7
  | 16 => 4
  | 17 => 5
  | 18 => 7
  | 19 => 6
  | 20 => 5
  | 21 => 4
  | 22 => 1
  | 23 => 2
  | 24 => 3
  | 25 => 3
  | 26 => 2
  | 27 => 1
  | _ => 0

def bMaskN (a : ℕ) : ℕ :=
  match a with
  | 0 => 170
  | 1 => 102
  | 2 => 195
  | 3 => 150
  | 4 => 240
  | 5 => 90
  | 6 => 51
  | 7 => 204
  | 8 => 150
  | 9 => 60
  | 10 => 165
  | 11 => 240
  | 12 => 102
  | 13 => 165
  | 14 => 240
  | 15 => 105
  | 16 => 195
  | 17 => 85
  | 18 => 170
  | 19 => 204
  | 20 => 153
  | 21 => 240
  | 22 => 102
  | 23 => 204
  | 24 => 90
  | 25 => 85
  | 26 => 60
  | 27 => 105
  | _ => 0

def BzEntryN (a i j : ℕ) : ℤ :=
  cond (Nat.beq j (Nat.xor i (bXorN a)))
    (cond (Nat.beq (Nat.land (Nat.shiftRight (bMaskN a) i) 1) 1) (Int.ofNat 1) (Int.negSucc 0))
    (Int.ofNat 0)

def BzEntry (a : Fin 28) (i j : Fin 8) : ℤ :=
  BzEntryN a.1 i.1 j.1

def KzEntryN (r a i l : ℕ) : ℤ :=
  Int.add
    (Int.mul (sigSignN r i) (BzEntryN a (piPermN r i) l))
    (Int.mul (sigSignN r l) (BzEntryN a i (piPermN r l)))

def KzEntry (r : Fin 7) (a : Fin 28) (i l : Fin 8) : ℤ :=
  sigSign r i * BzEntry a (piPerm r i) l + sigSign r l * BzEntry a i (piPerm r l)

lemma KzEntry_eq_N (r : Fin 7) (a : Fin 28) (i l : Fin 8) :
    KzEntry r a i l = KzEntryN r.1 a.1 i.1 l.1 := by
  change sigSign r i * BzEntryN a.1 (piPerm r i).1 l.1 +
      sigSign r l * BzEntryN a.1 i.1 (piPerm r l).1 =
    sigSignN r.1 i.1 * BzEntryN a.1 (piPermN r.1 i.1) l.1 +
      sigSignN r.1 l.1 * BzEntryN a.1 i.1 (piPermN r.1 l.1)
  rw [sigSign_eq_N r i, sigSign_eq_N r l, piPerm_val r i, piPerm_val r l]

def MzN (r a i j k l : ℕ) : ℤ :=
  Int.sub
    (Int.sub
      (Int.add
        (cond (Nat.beq k (piPermN r j)) (Int.mul (sigSignN r j) (KzEntryN r a i l)) (Int.ofNat 0))
        (cond (Nat.beq l (piPermN r i)) (Int.mul (sigSignN r i) (KzEntryN r a j k)) (Int.ofNat 0)))
      (Int.add
        (cond (Nat.beq k (piPermN r i)) (Int.mul (sigSignN r i) (KzEntryN r a j l)) (Int.ofNat 0))
        (cond (Nat.beq l (piPermN r j)) (Int.mul (sigSignN r j) (KzEntryN r a i k)) (Int.ofNat 0))))
    (Int.mul (Int.ofNat 2)
      (Int.add
        (cond (Nat.beq j (piPermN r i)) (Int.mul (sigSignN r i) (KzEntryN r a k l)) (Int.ofNat 0))
        (cond (Nat.beq l (piPermN r k)) (Int.mul (sigSignN r k) (KzEntryN r a i j)) (Int.ofNat 0))))

def Mz (r : Fin 7) (a : Fin 28) (i j k l : Fin 8) : ℤ :=
  (if k = piPerm r j then sigSign r j * KzEntry r a i l else 0) +
    (if l = piPerm r i then sigSign r i * KzEntry r a j k else 0) -
    ((if k = piPerm r i then sigSign r i * KzEntry r a j l else 0) +
      (if l = piPerm r j then sigSign r j * KzEntry r a i k else 0)) -
    2 * ((if j = piPerm r i then sigSign r i * KzEntry r a k l else 0) +
      (if l = piPerm r k then sigSign r k * KzEntry r a i j else 0))

lemma cond_piPerm (r : Fin 7) (u v : Fin 8) (z : ℤ) :
    (if v = piPerm r u then z else 0) = cond (Nat.beq v.1 (piPermN r.1 u.1)) z 0 := by
  rw [← cond_beq_fin v (piPerm r u) z, piPerm_val r u]

lemma Mz_eq_N (r : Fin 7) (a : Fin 28) (i j k l : Fin 8) :
    Mz r a i j k l = MzN r.1 a.1 i.1 j.1 k.1 l.1 := by
  change Mz r a i j k l =
    (cond (Nat.beq k.1 (piPermN r.1 j.1)) (sigSignN r.1 j.1 * KzEntryN r.1 a.1 i.1 l.1) 0) +
      (cond (Nat.beq l.1 (piPermN r.1 i.1)) (sigSignN r.1 i.1 * KzEntryN r.1 a.1 j.1 k.1) 0) -
      ((cond (Nat.beq k.1 (piPermN r.1 i.1)) (sigSignN r.1 i.1 * KzEntryN r.1 a.1 j.1 l.1) 0) +
        (cond (Nat.beq l.1 (piPermN r.1 j.1)) (sigSignN r.1 j.1 * KzEntryN r.1 a.1 i.1 k.1) 0)) -
      2 * ((cond (Nat.beq j.1 (piPermN r.1 i.1)) (sigSignN r.1 i.1 * KzEntryN r.1 a.1 k.1 l.1) 0) +
        (cond (Nat.beq l.1 (piPermN r.1 k.1)) (sigSignN r.1 k.1 * KzEntryN r.1 a.1 i.1 j.1) 0))
  dsimp only [Mz]
  simp only [KzEntry_eq_N, sigSign_eq_N, cond_piPerm]

def otherIdxN (s k : ℕ) : ℕ :=
  cond (Nat.ble (Nat.add k 1) s) k (Nat.add k 1)

def varAN (m : ℕ) : ℕ :=
  cond (Nat.ble m 34) (Nat.div m 5) (Nat.sub m 28)

private theorem varAN_lt_all : ∀ m : Fin 56, varAN m.1 < 28 := by
  decide +kernel

def varA (m : Fin 56) : Fin 28 := ⟨varAN m.1, varAN_lt_all m⟩

def varCN (m r : ℕ) : ℤ :=
  cond (Nat.ble m 34)
    (cond (Nat.beq r (otherIdxN (Nat.div m 5) (Nat.mod m 5))) (Int.ofNat 5)
      (cond (Nat.beq r (Nat.div m 5)) (Int.ofNat 0) (Int.negSucc 0)))
    (cond (Nat.beq r (pair21Fst (Nat.sub m 35))) (Int.ofNat 1)
      (cond (Nat.beq r (pair21Snd (Nat.sub m 35))) (Int.negSucc 0) (Int.ofNat 0)))

def varC (m : Fin 56) (r : Fin 7) : ℤ := varCN m.1 r.1

def lsPairN (t s u v x y : ℕ) : ℤ :=
  cond (Nat.beq v (piPermN t u))
    (cond (Nat.beq y (piPermN s x))
      (Int.mul (sigSignN t u) (sigSignN s x))
      (Int.ofNat 0))
    (Int.ofNat 0)

def stTermN (s t i j k l : ℕ) : ℤ :=
  Int.add
    (cond (Nat.beq j (piPermN t i))
      (cond (Nat.beq l (piPermN t (piPermN s k)))
        (Int.mul (sigSignN t i) (Int.mul (sigSignN s k) (sigSignN t (piPermN s k))))
        (Int.ofNat 0))
      (Int.ofNat 0))
    (cond (Nat.beq l (piPermN t k))
      (cond (Nat.beq j (piPermN t (piPermN s i)))
        (Int.mul (Int.mul (sigSignN s i) (sigSignN t (piPermN s i))) (sigSignN t k))
        (Int.ofNat 0))
      (Int.ofNat 0))

def stCrossN (s t i j k l : ℕ) : ℤ :=
  Int.mul (Int.negSucc 1)
    (Int.sub
      (Int.sub
        (Int.add (lsPairN t s i l j k) (lsPairN s t i l j k))
        (Int.add (lsPairN t s j l i k) (lsPairN s t j l i k)))
      (Int.mul (Int.ofNat 2)
        (Int.add (lsPairN t s i j k l) (lsPairN s t i j k l))))

def T56N (m i j k l : ℕ) : ℤ :=
  cond (Nat.ble m 34)
    (Int.sub
      (stTermN (Nat.div m 5) (otherIdxN (Nat.div m 5) (Nat.mod m 5)) i j k l)
      (stTermN (Nat.div m 5) (otherIdxN (Nat.div m 5) 5) i j k l))
    (stCrossN (pair21Fst (Nat.sub m 35)) (pair21Snd (Nat.sub m 35)) i j k l)

def T56 (m : Fin 56) (i j k l : Fin 8) : ℤ :=
  T56N m.1 i.1 j.1 k.1 l.1

def basisOrthOkN (u : ℕ) : Bool :=
  (List.range 8).all fun v =>
    (List.range 8).all fun i =>
      (List.range 8).all fun j =>
        ibeq (isum ((List.range 28).map fun a => Int.mul (BzEntryN a u v) (BzEntryN a i j)))
          (Int.sub
            (cond (Bool.and (Nat.beq u i) (Nat.beq v j)) (Int.ofNat 4) (Int.ofNat 0))
            (cond (Bool.and (Nat.beq u j) (Nat.beq v i)) (Int.ofNat 4) (Int.ofNat 0)))

private theorem basisOrthOkN_0 : basisOrthOkN 0 = true := by
  decide +kernel
private theorem basisOrthOkN_1 : basisOrthOkN 1 = true := by
  decide +kernel
private theorem basisOrthOkN_2 : basisOrthOkN 2 = true := by
  decide +kernel
private theorem basisOrthOkN_3 : basisOrthOkN 3 = true := by
  decide +kernel
private theorem basisOrthOkN_4 : basisOrthOkN 4 = true := by
  decide +kernel
private theorem basisOrthOkN_5 : basisOrthOkN 5 = true := by
  decide +kernel
private theorem basisOrthOkN_6 : basisOrthOkN 6 = true := by
  decide +kernel
private theorem basisOrthOkN_7 : basisOrthOkN 7 = true := by
  decide +kernel

lemma basisOrth_all (u v i j : Fin 8) :
    ∑ a : Fin 28, BzEntry a u v * BzEntry a i j =
      (if u = i ∧ v = j then 4 else 0) - (if u = j ∧ v = i then 4 else 0) := by
  have hu : basisOrthOkN u.1 = true := by
    fin_cases u
    · exact basisOrthOkN_0
    · exact basisOrthOkN_1
    · exact basisOrthOkN_2
    · exact basisOrthOkN_3
    · exact basisOrthOkN_4
    · exact basisOrthOkN_5
    · exact basisOrthOkN_6
    · exact basisOrthOkN_7
  have hv := of_rangeAll hu v
  have hi := of_rangeAll hv i
  have hj := of_rangeAll hi j
  have heq := ibeq_eq_true hj
  rw [isum_eq, rangeSum_eq] at heq
  change (∑ a : Fin 28, BzEntry a u v * BzEntry a i j) =
    cond (Bool.and (Nat.beq u.1 i.1) (Nat.beq v.1 j.1)) 4 0 -
      cond (Bool.and (Nat.beq u.1 j.1) (Nat.beq v.1 i.1)) 4 0 at heq
  rw [cond_and_beq_fin u i v j 4, cond_and_beq_fin u j v i 4] at heq
  exact heq

def mForAN (a : ℕ) : List ℕ :=
  cond (Nat.ble a 6)
    [Nat.mul 5 a, Nat.add (Nat.mul 5 a) 1, Nat.add (Nat.mul 5 a) 2,
      Nat.add (Nat.mul 5 a) 3, Nat.add (Nat.mul 5 a) 4]
    [Nat.add a 28]

private theorem mForAN_eq_filter :
    ∀ a : Fin 28, mForAN a.1 = (List.range 56).filter (fun m => Nat.beq (varAN m) a.1) := by
  decide +kernel

def mzRhsTermN (m r i j k l : ℕ) : ℤ :=
  cond (ibeq (varCN m r) (Int.ofNat 0)) (Int.ofNat 0) (Int.mul (varCN m r) (T56N m i j k l))

lemma mzRhsTermN_eq (m r i j k l : ℕ) :
    mzRhsTermN m r i j k l = varCN m r * T56N m i j k l := by
  dsimp only [mzRhsTermN]
  cases h : ibeq (varCN m r) (Int.ofNat 0)
  · rfl
  · have hz : varCN m r = 0 := ibeq_eq_true h
    change (0 : ℤ) = varCN m r * T56N m i j k l
    rw [hz, zero_mul]

def mzDecompOkN (a : ℕ) : Bool :=
  (List.range 7).all fun r =>
    (List.range 8).all fun i =>
      (List.range 8).all fun j =>
        (List.range 8).all fun k =>
          (List.range 8).all fun l =>
            ibeq (MzN r a i j k l)
              (isum ((mForAN a).map fun m => mzRhsTermN m r i j k l))

private theorem mzDecompOkN_0 : mzDecompOkN 0 = true := by
  decide +kernel
private theorem mzDecompOkN_1 : mzDecompOkN 1 = true := by
  decide +kernel
private theorem mzDecompOkN_2 : mzDecompOkN 2 = true := by
  decide +kernel
private theorem mzDecompOkN_3 : mzDecompOkN 3 = true := by
  decide +kernel
private theorem mzDecompOkN_4 : mzDecompOkN 4 = true := by
  decide +kernel
private theorem mzDecompOkN_5 : mzDecompOkN 5 = true := by
  decide +kernel
private theorem mzDecompOkN_6 : mzDecompOkN 6 = true := by
  decide +kernel
private theorem mzDecompOkN_7 : mzDecompOkN 7 = true := by
  decide +kernel
private theorem mzDecompOkN_8 : mzDecompOkN 8 = true := by
  decide +kernel
private theorem mzDecompOkN_9 : mzDecompOkN 9 = true := by
  decide +kernel
private theorem mzDecompOkN_10 : mzDecompOkN 10 = true := by
  decide +kernel
private theorem mzDecompOkN_11 : mzDecompOkN 11 = true := by
  decide +kernel
private theorem mzDecompOkN_12 : mzDecompOkN 12 = true := by
  decide +kernel
private theorem mzDecompOkN_13 : mzDecompOkN 13 = true := by
  decide +kernel
private theorem mzDecompOkN_14 : mzDecompOkN 14 = true := by
  decide +kernel
private theorem mzDecompOkN_15 : mzDecompOkN 15 = true := by
  decide +kernel
private theorem mzDecompOkN_16 : mzDecompOkN 16 = true := by
  decide +kernel
private theorem mzDecompOkN_17 : mzDecompOkN 17 = true := by
  decide +kernel
private theorem mzDecompOkN_18 : mzDecompOkN 18 = true := by
  decide +kernel
private theorem mzDecompOkN_19 : mzDecompOkN 19 = true := by
  decide +kernel
private theorem mzDecompOkN_20 : mzDecompOkN 20 = true := by
  decide +kernel
private theorem mzDecompOkN_21 : mzDecompOkN 21 = true := by
  decide +kernel
private theorem mzDecompOkN_22 : mzDecompOkN 22 = true := by
  decide +kernel
private theorem mzDecompOkN_23 : mzDecompOkN 23 = true := by
  decide +kernel
private theorem mzDecompOkN_24 : mzDecompOkN 24 = true := by
  decide +kernel
private theorem mzDecompOkN_25 : mzDecompOkN 25 = true := by
  decide +kernel
private theorem mzDecompOkN_26 : mzDecompOkN 26 = true := by
  decide +kernel
private theorem mzDecompOkN_27 : mzDecompOkN 27 = true := by
  decide +kernel

lemma list_sum_filter_bool {α : Type} (L : List α) (b : α → Bool) (f : α → ℤ) :
    ((L.filter b).map f).sum = (L.map (fun x => cond (b x) (f x) 0)).sum := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    cases h : b hd <;> simp [h, ih]

lemma mzDecomp_all (r : Fin 7) (a : Fin 28) (i j k l : Fin 8) :
    Mz r a i j k l = ∑ m : Fin 56, if varA m = a then varC m r * T56 m i j k l else 0 := by
  have ha : mzDecompOkN a.1 = true := by
    fin_cases a
    · exact mzDecompOkN_0
    · exact mzDecompOkN_1
    · exact mzDecompOkN_2
    · exact mzDecompOkN_3
    · exact mzDecompOkN_4
    · exact mzDecompOkN_5
    · exact mzDecompOkN_6
    · exact mzDecompOkN_7
    · exact mzDecompOkN_8
    · exact mzDecompOkN_9
    · exact mzDecompOkN_10
    · exact mzDecompOkN_11
    · exact mzDecompOkN_12
    · exact mzDecompOkN_13
    · exact mzDecompOkN_14
    · exact mzDecompOkN_15
    · exact mzDecompOkN_16
    · exact mzDecompOkN_17
    · exact mzDecompOkN_18
    · exact mzDecompOkN_19
    · exact mzDecompOkN_20
    · exact mzDecompOkN_21
    · exact mzDecompOkN_22
    · exact mzDecompOkN_23
    · exact mzDecompOkN_24
    · exact mzDecompOkN_25
    · exact mzDecompOkN_26
    · exact mzDecompOkN_27
  have hr := of_rangeAll ha r
  have hi := of_rangeAll hr i
  have hj := of_rangeAll hi j
  have hk := of_rangeAll hj k
  have hl := of_rangeAll hk l
  have heq := ibeq_eq_true hl
  rw [Mz_eq_N, heq, isum_eq, mForAN_eq_filter a]
  simp only [mzRhsTermN_eq]
  rw [list_sum_filter_bool (List.range 56) (fun m => Nat.beq (varAN m) a.1)
    (fun m => varCN m r.1 * T56N m i.1 j.1 k.1 l.1)]
  rw [rangeSum_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact cond_beq_fin (varA m) a (varC m r * T56 m i j k l)

def certDenN (m : ℕ) : ℤ :=
  cond (Nat.ble m 34) (Int.ofNat 832) (Int.ofNat 112)

def certDen (m : Fin 56) : ℤ := certDenN m.1

lemma certDen_pos (m0 : Fin 56) : (0 : ℤ) < certDen m0 := by
  dsimp only [certDen, certDenN]
  cases Nat.ble m0.1 34 <;> decide

def certRow_0 : List ℕ := [31326915, 37915011, 36047242, 36407719, 36407726, 33524162, 33524610, 29199299, 31067082, 30706663, 30706670, 35232119, 33888651, 33659311, 33233867, 33659878, 35233253, 35240259, 34027879, 34027886, 31996353, 33470931, 33667557, 33667575, 31996801, 33471379, 33668005, 33668023, 35241411, 34029031, 34029038, 33278854, 33278919, 33279428, 33283525]
def certRow_1 : List ℕ := [35783307, 33524099, 37915074, 31066571, 30706150, 36407791, 37915522, 31067019, 30706598, 36408239, 33590211, 35232119, 33888714, 33462766, 33889162, 33463207, 35233253, 35236162, 33106278, 34023791, 35137921, 33663379, 33466789, 33466807, 31992769, 33467347, 33663973, 33663991, 35237314, 33107430, 34024943, 33278854, 33278919, 33279428, 33283525]
def certRow_2 : List ℕ := [31327045, 29197701, 31065484, 36406679, 36406686, 33588676, 33589124, 37914565, 36046796, 30705623, 30705630, 35230967, 33232269, 33658271, 33888205, 33658838, 35233235, 35235653, 33105751, 33105758, 33269638, 33269703, 31992769, 33663955, 33467365, 33663991, 33271234, 31996801, 33667987, 33471397, 33668023, 33275331, 35249605, 33119703, 33119710]
def certRow_3 : List ℕ := [35783437, 33588613, 29197764, 36046285, 30705110, 36406751, 29198212, 36046733, 30705558, 36407199, 33523653, 35230967, 33232332, 33461726, 33232780, 33462167, 35233235, 35235588, 34023190, 33105695, 33269638, 33269703, 35137921, 33466771, 33663397, 33466807, 33271234, 31996353, 33667539, 33470949, 33667575, 33275331, 35245508, 34033110, 33115615]
def certRow_4 : List ℕ := [31327175, 37913863, 36046094, 36406549, 36406556, 33523014, 33523462, 29198151, 31065934, 30705493, 30705500, 35230949, 33887503, 33658141, 33232719, 33658708, 35232083, 33269508, 33269573, 35235783, 34023381, 34023388, 33270082, 31992769, 33663955, 33663973, 33467383, 33274179, 31996353, 33667539, 33667557, 33470967, 35244999, 34032597, 34032604]
def certRow_5 : List ℕ := [31327427, 29198659, 31066442, 30706023, 30706030, 33589697, 33590145, 29199811, 31067594, 30707175, 30707182, 33237331, 33466743, 31893935, 31894502, 33238483, 33467877, 35240323, 34027943, 34027950, 31996354, 33667531, 33667558, 33470959, 31996802, 33667979, 33668006, 33471407, 31898563, 33111015, 33111022, 33868677, 33868740, 33279431, 33283526]
def certRow_6 : List ℕ := [35783297, 33589571, 29198785, 31066579, 36407781, 36407799, 29199233, 31067027, 36408229, 36408247, 33590723, 35133762, 33462603, 33462630, 33659247, 35232129, 33102245, 33102263, 31890369, 34020325, 34020343, 35134914, 33463755, 33463782, 33660399, 31893935, 33892810, 33466862, 33893258, 33467303, 31894502, 33868677, 33868740, 33279431, 33283526]
def certRow_7 : List ℕ := [29197126, 30704463, 31064916, 30704477, 33522628, 31327622, 33523524, 37914566, 36407247, 36046804, 36407261, 31888623, 33887565, 33461599, 33855301, 31889286, 33101711, 33101725, 33855431, 33856449, 35134914, 33660363, 33660390, 33660399, 33662925, 33892310, 35236811, 31996802, 33471371, 33471398, 33471407, 33864643, 35249606, 34037199, 34037213]
def certRow_8 : List ℕ := [29197063, 36406030, 36045589, 30704412, 33522565, 35784149, 33588997, 29198215, 36407182, 36046741, 30705564, 35230950, 33887500, 33658142, 33855236, 33855366, 31889351, 34019278, 33101788, 33266049, 35134914, 33660363, 33463782, 33463791, 33466252, 33236887, 31893899, 33274243, 31996354, 33470923, 33667558, 33667567, 35245511, 33115598, 34033116]
def certRow_9 : List ℕ := [33588038, 37913540, 36406221, 31065046, 30704607, 35783958, 37914436, 36407117, 31065942, 30705503, 33523654, 31888623, 33887695, 33658333, 31889156, 33101581, 34019103, 33855301, 33855431, 35133762, 33659211, 33659238, 33659247, 33856449, 33466191, 33892180, 35236811, 31996354, 33470923, 33470950, 33470959, 33864643, 31902660, 33115085, 34032607]
def certRow_10 : List ℕ := [35783883, 29198658, 36047179, 36407654, 30706031, 33524097, 33590209, 29199810, 36048331, 36408806, 30707183, 31992195, 33466762, 33466791, 33466798, 35236290, 33106406, 34023919, 35236738, 33106854, 34024367, 35138499, 33663946, 33663975, 33663982, 33896787, 33667447, 31898094, 31898535, 33897939, 33668581, 33278852, 33868741, 33869254, 33283527]
def certRow_11 : List ℕ := [31326913, 33589570, 37915009, 36047251, 30706085, 30706103, 29199297, 31067091, 36408293, 36408311, 33590722, 31988035, 33462602, 33462631, 33462638, 35232193, 33102309, 33102327, 35232641, 33102757, 33102775, 31989187, 33463754, 33463783, 33463790, 33896870, 33470895, 31898094, 31898535, 33897419, 33471462, 33278852, 33868741, 33869254, 33283527]
def certRow_12 : List ℕ := [29197127, 36406094, 30704469, 36045660, 33588100, 33523012, 29197703, 36406670, 30705045, 36046236, 35784647, 35230958, 33854789, 33854854, 31888839, 34018766, 33101269, 33462102, 33888095, 33266561, 31989187, 33660362, 33660391, 33463790, 33466253, 33892255, 33270658, 35138499, 33467338, 33467367, 33663982, 35240842, 35249607, 33119694, 34037205]
def certRow_13 : List ℕ := [37913350, 36406031, 30704404, 31064861, 33522629, 33588485, 37914054, 36406735, 30705108, 31065565, 35784582, 35230951, 33854724, 31888774, 33101199, 34018708, 33854919, 33232652, 33462039, 33266113, 31989187, 33660362, 33463783, 33660398, 33466316, 33236951, 31992195, 33663370, 33466791, 33663406, 33270210, 35240394, 31903174, 33115599, 34033108]
def certRow_14 : List ℕ := [33522438, 37913541, 30704588, 30704599, 36045790, 29197573, 36406540, 36406551, 31065374, 33523142, 35784517, 35230951, 33854724, 31888709, 34018636, 34018647, 33854919, 33232847, 33658836, 31988035, 33659210, 33462631, 33659246, 33266113, 33662735, 33892125, 33270210, 35138499, 33467338, 33663975, 33467374, 35240394, 31902661, 34032588, 34032599]
def certRow_15 : List ℕ := [29197509, 31065292, 36406487, 36406494, 33523137, 33523585, 31328581, 29199813, 31067596, 36408791, 36408798, 33236755, 33466167, 33269635, 33269698, 35236255, 35236741, 33106839, 33106846, 31992772, 33663949, 33467350, 33663967, 33861063, 35240406, 31996804, 33667981, 33471382, 33667999, 31898565, 34028503, 34028510, 33865158, 33476051, 33246693]
def certRow_16 : List ℕ := [37913286, 36405967, 36045524, 36405981, 33588162, 33589058, 31328646, 37915590, 36408271, 36047828, 36408285, 33888038, 33462063, 33265475, 33265601, 35232095, 31890310, 33102735, 33102749, 33856455, 35134916, 33660365, 33463766, 33463775, 35240397, 31996804, 33471373, 33667990, 33667999, 33864645, 31899078, 33111503, 33111517, 33475531, 33901542]
def certRow_17 : List ℕ := [37913223, 30704270, 36405909, 31064732, 33588099, 33523011, 35785180, 29199239, 36408206, 30706581, 36047772, 33887527, 33658158, 33264962, 33854849, 31889750, 33856390, 31890375, 34020302, 33102805, 35134916, 33660365, 33660374, 33660383, 31893901, 33270661, 31992772, 33467341, 33467350, 33467359, 31894983, 34024910, 33107413, 33672074, 33246119]
def certRow_18 : List ℕ := [35783425, 33588421, 37914049, 30705107, 36046309, 30705143, 37914497, 30705555, 36046757, 30705591, 33590725, 35132612, 33461453, 33658070, 33461471, 31888769, 34018707, 34018743, 35231681, 33101779, 33101815, 35134916, 33463757, 33660374, 33463775, 33269635, 33269698, 35236255, 33892812, 33663454, 33861063, 33896844, 33667479, 35240406, 33865158]
def certRow_19 : List ℕ := [33522374, 29197250, 30704587, 31065062, 30704623, 35783938, 29198146, 30705483, 31065958, 30705519, 33524678, 35132612, 33658061, 33461462, 33461471, 35231042, 34018635, 34018671, 33265475, 33265601, 35232095, 33888719, 33659357, 33856455, 35235778, 34023371, 34023407, 31992772, 33467341, 33663958, 33663967, 33667407, 33896797, 35240397, 33864645]
def certRow_20 : List ℕ := [37913796, 31065293, 36406486, 30704863, 33523073, 33589185, 35785028, 37916100, 31067597, 36408790, 30707167, 33236819, 33466231, 33269634, 33859523, 35137925, 33663372, 33466775, 33466782, 31893956, 33106390, 34023903, 31894494, 33861062, 31897988, 33110422, 34027935, 31996357, 33470924, 33667543, 33667550, 31898519, 33275335, 33480147, 33250789]
def certRow_21 : List ℕ := [29196999, 36405966, 36045525, 30704348, 33588098, 33523458, 37915015, 30706062, 31066517, 36407708, 35785685, 33855235, 33232715, 33658726, 33265537, 35232094, 33266054, 35232199, 33102286, 34019804, 35134917, 33463756, 33660375, 33463774, 33864068, 31996357, 33667532, 33470935, 33667550, 31898508, 35241415, 33111502, 34029020, 33475467, 33901478]
def certRow_22 : List ℕ := [37913222, 36405903, 30704276, 31064733, 33522627, 33588483, 29198790, 30706127, 36407764, 36047325, 35785629, 33854722, 33658215, 33887598, 33265089, 35232087, 35232134, 34019727, 33102228, 33266119, 35134917, 33463756, 33463767, 33660382, 35137925, 33466764, 33466775, 33663390, 33860036, 31894476, 31894982, 33107407, 34024916, 33475530, 33901543]
def certRow_23 : List ℕ := [35783489, 33522884, 37913985, 30705043, 36046245, 30705079, 29198273, 36407251, 31066085, 36407287, 33525188, 35132613, 33658060, 33461463, 33461470, 35231169, 33101267, 33101303, 35231617, 33101715, 33101751, 35134917, 33660364, 33463767, 33463774, 33269634, 33859523, 33893261, 33467295, 31894494, 33861062, 31898519, 33471446, 33897439, 33275335]
def certRow_24 : List ℕ := [33522310, 37913539, 30704586, 36406247, 31065070, 29197571, 36406538, 30704935, 36046126, 35784515, 33589702, 35132613, 33461452, 33461463, 33658078, 33854722, 33265089, 31889155, 34019082, 33101607, 35232087, 33266119, 33889231, 33463252, 31893443, 34023370, 33105895, 33663311, 33892701, 33860036, 31894476, 31996357, 33667532, 33667543, 33470942]
def certRow_25 : List ℕ := [29197511, 31065294, 30704853, 30704860, 33588545, 33588993, 29198663, 31066446, 30706005, 30706012, 31329735, 33859331, 33859394, 33236883, 33466277, 33270085, 31893917, 35236295, 34023893, 34023900, 31992774, 33663951, 33663956, 33467357, 33274180, 31996358, 33667535, 33667540, 33470941, 31898516, 31898567, 33110997, 33111004, 33475475, 33246117]
def certRow_26 : List ℕ := [29196996, 30704333, 36045526, 36405983, 33522498, 33589186, 35785092, 29199300, 30706637, 36047830, 36408287, 33855297, 33888166, 33462191, 33265603, 35133766, 33659215, 33659220, 33659229, 35232196, 34019789, 33102303, 33266629, 31890909, 35240260, 34027853, 33110367, 31996358, 33470927, 33470932, 33470941, 35240847, 33864647, 33676747, 33906159]
def certRow_27 : List ℕ := [29196933, 36405900, 36405911, 31064734, 33522435, 33523139, 37915077, 30706124, 30706135, 36047326, 35785605, 33264897, 33658279, 33887662, 33265090, 35133766, 33659215, 33462612, 33462621, 33266116, 35232709, 33102796, 33102807, 35233236, 35236165, 33106252, 33106263, 31893903, 33270215, 31992774, 33467343, 33663956, 33663965, 33476042, 33902055]
def certRow_28 : List ℕ := [33587908, 37913410, 36406091, 36045670, 36406127, 35784066, 29198274, 30705611, 31066086, 30705647, 33590212, 35132614, 33658063, 33658068, 33658077, 35231170, 34018763, 34018799, 33855297, 33265603, 33233805, 33659807, 33266629, 31890909, 31893314, 33105739, 33105775, 31992774, 33467343, 33467348, 33467357, 35240847, 33864647, 33471949, 33897951]
def certRow_29 : List ℕ := [33587845, 37913347, 30704394, 36406055, 31064878, 37914051, 30705098, 36406759, 31065582, 35784579, 33524165, 35132614, 33658063, 33461460, 33461469, 33264897, 33265090, 35231683, 33101770, 34019303, 33233292, 33462679, 33266116, 35233236, 31893251, 34023178, 33105703, 31893903, 33270215, 33664460, 33893847, 31996358, 33470927, 33667540, 33667549]
def certRow_30 : List ℕ := [29197510, 36046031, 36406484, 30704861, 33522945, 33589057, 29198662, 36047183, 36407636, 30706013, 35786191, 33269506, 33859395, 33892307, 33662949, 33859908, 31992199, 33466766, 33466773, 33466780, 35236742, 33106836, 34024349, 31894492, 33274181, 35240326, 33110420, 34027933, 31898069, 35142535, 33667982, 33667989, 33667996, 33672147, 33901541]
def certRow_31 : List ℕ := [29196997, 36405964, 31064791, 36405982, 33587970, 33589122, 37915013, 30706060, 36047255, 30706078, 31329221, 33265409, 33265539, 33888203, 33462246, 31988039, 33659214, 33659221, 33462620, 33266052, 35232645, 33102732, 33102750, 35233244, 35240261, 33110348, 33110366, 33274246, 35240398, 35142535, 33471374, 33471381, 33667996, 33476043, 33902054]
def certRow_32 : List ℕ := [37913220, 36405901, 36405910, 36045471, 33522499, 33523075, 31328708, 29199236, 30706573, 30706582, 31067039, 33264961, 33265026, 33887690, 33461742, 31988039, 33659214, 33462613, 33659228, 35232132, 34019725, 34019734, 33266565, 35233237, 31893828, 33106253, 33106262, 31992199, 33663374, 33466773, 33663388, 33270662, 35236814, 33480138, 33906151]
def certRow_33 : List ℕ := [33522308, 37913411, 30704458, 31064935, 36406126, 37913987, 30705034, 31065511, 36406702, 35784679, 33590148, 31986887, 33658062, 33461461, 33658076, 33264961, 33265026, 35231619, 33101706, 34019246, 33266565, 33889229, 33659862, 35233237, 31893315, 34023242, 33105774, 33270662, 35236814, 33664461, 33893846, 35142535, 33471374, 33667989, 33471388]
def certRow_34 : List ℕ := [33587909, 29197058, 30704395, 36406054, 36045615, 35784175, 29198210, 30705547, 36407206, 36046767, 33524101, 31986887, 33658062, 33658069, 33461468, 35231106, 34018699, 33101222, 33265409, 33265539, 33266052, 33888716, 33659358, 35233244, 35235586, 34023179, 33105702, 31992199, 33663374, 33663381, 33466780, 33274246, 35240398, 33668556, 33897943]
def certRow_35 : List ℕ := [33424065, 33686722, 33524043, 33589606, 33524079, 33589651, 33589669, 33589687, 33524691, 33524709, 33524727, 33525195, 33590758, 33525231, 33462602, 33528167, 33528174, 33593793, 33626579, 33594241, 33627027, 33463754, 33529319, 33529326, 33663370, 33597863, 33597870, 33532354, 33630667, 33532802, 33631115, 33467338, 33532903, 33532910]
def certRow_36 : List ℕ := [33424001, 33424579, 33524042, 33589607, 33589614, 33589715, 33589733, 33589751, 33590163, 33590181, 33590199, 33525194, 33590759, 33590766, 33659211, 33593702, 33528175, 33528193, 33495443, 33594305, 33627091, 33660363, 33594854, 33529327, 33601923, 33634698, 33667531, 33602022, 33536495, 33667979, 33602470, 33536943, 33536963, 33504202]
def certRow_37 : List ℕ := [33424193, 33522893, 33522902, 33588447, 33523091, 33523109, 33523127, 33589203, 33589221, 33589239, 33687876, 33525197, 33525206, 33590751, 33461452, 33592535, 33592542, 33527233, 33494501, 33527681, 33494949, 33463756, 33594839, 33594846, 33663372, 33532311, 33532318, 33532356, 33630669, 33536388, 33634701, 33470924, 33602007, 33602014]
def certRow_38 : List ℕ := [33686273, 33588428, 33588439, 33588446, 33588691, 33588709, 33588727, 33589139, 33589157, 33589175, 33687877, 33590732, 33590743, 33590750, 33461453, 33592534, 33527007, 33527169, 33494437, 33593281, 33626085, 33463757, 33594838, 33529311, 33532805, 33500044, 33467341, 33598422, 33532895, 33471373, 33602454, 33536927, 33602501, 33635276]
def certRow_39 : List ℕ := [33424321, 33522895, 33588436, 33522909, 33588499, 33588517, 33588535, 33523539, 33523557, 33523575, 33524047, 33589588, 33524061, 33689030, 33461454, 33526997, 33527004, 33592641, 33625463, 33593089, 33625911, 33462606, 33528149, 33528156, 33663374, 33597845, 33597852, 33532806, 33631119, 33536390, 33634703, 33471374, 33536917, 33536924]
def certRow_40 : List ℕ := [33424257, 33522894, 33588437, 33588444, 33588563, 33588581, 33588599, 33589011, 33589029, 33589047, 33524046, 33589589, 33589596, 33426887, 33658063, 33592532, 33527005, 33527041, 33494327, 33593153, 33625975, 33659215, 33593684, 33528157, 33597895, 33630670, 33663951, 33598420, 33532893, 33667535, 33602004, 33536477, 33536967, 33504206]
def certRow_41 : List ℕ := [33686155, 33686211, 33524106, 33589671, 33589678, 33524171, 33589734, 33524207, 33524619, 33590182, 33524655, 33590218, 33524711, 33524718, 33597762, 33499467, 33663379, 33532325, 33532343, 33467347, 33598437, 33598455, 33598914, 33500619, 33536323, 33503562, 33667539, 33536485, 33536503, 33667987, 33536933, 33536951, 33537475, 33504714]
def certRow_42 : List ℕ := [33587917, 33587926, 33522399, 33588043, 33522534, 33588079, 33424770, 33523659, 33589222, 33523695, 33687940, 33590221, 33590230, 33524703, 33526991, 33461460, 33527005, 33527234, 33494502, 33593679, 33659220, 33593693, 33593796, 33495510, 33597250, 33630054, 33598415, 33663956, 33598429, 33601860, 33503574, 33536463, 33470932, 33536477]
def certRow_43 : List ℕ := [33522380, 33522391, 33522398, 33522443, 33588006, 33522479, 33686978, 33523595, 33589158, 33523631, 33589644, 33589655, 33589662, 33426373, 33526990, 33461461, 33592540, 33527170, 33625519, 33593678, 33659221, 33528156, 33594245, 33627031, 33531650, 33629999, 33532302, 33466773, 33597852, 33601861, 33634647, 33536910, 33471381, 33602460]
def certRow_44 : List ℕ := [33587919, 33522388, 33587933, 33588171, 33522662, 33588207, 33686786, 33589067, 33523558, 33589103, 33687942, 33590223, 33524692, 33590237, 33592525, 33461462, 33527007, 33592642, 33625446, 33594246, 33627028, 33529293, 33660374, 33594847, 33597378, 33630182, 33532877, 33663958, 33598431, 33602445, 33471382, 33536927, 33603014, 33635796]
def certRow_45 : List ℕ := [33587918, 33522389, 33522396, 33588107, 33522598, 33588143, 33686850, 33523467, 33589030, 33523503, 33524110, 33589653, 33589660, 33688519, 33526988, 33658071, 33527006, 33527042, 33625391, 33528263, 33626581, 33594828, 33463767, 33594846, 33597314, 33499055, 33532300, 33663383, 33532318, 33536460, 33667543, 33536478, 33537479, 33635797]
def certRow_46 : List ℕ := [33587853, 33587862, 33522335, 33588042, 33522535, 33522542, 33588618, 33523111, 33523118, 33687527, 33688004, 33524621, 33524630, 33590175, 33592526, 33526997, 33658076, 33593219, 33494951, 33528142, 33593685, 33462620, 33528196, 33495455, 33531715, 33630055, 33597764, 33630559, 33532302, 33597845, 33466780, 33536910, 33602453, 33471388]
def certRow_47 : List ℕ := [33522316, 33522327, 33522334, 33522442, 33588007, 33588014, 33523146, 33588711, 33588718, 33687470, 33589708, 33589719, 33589726, 33688453, 33526991, 33592532, 33658077, 33527747, 33626094, 33593679, 33528148, 33462621, 33594309, 33627102, 33597187, 33498926, 33597765, 33630558, 33532879, 33598420, 33663965, 33601999, 33536468, 33470941]
def certRow_48 : List ℕ := [33587855, 33522324, 33587869, 33588170, 33522663, 33522670, 33522954, 33588519, 33588526, 33687363, 33524175, 33589716, 33524189, 33688454, 33526988, 33526999, 33658078, 33527555, 33625902, 33528198, 33626525, 33594828, 33594839, 33463774, 33531843, 33630190, 33597836, 33597847, 33466782, 33598918, 33500637, 33601996, 33602007, 33470942]
def certRow_49 : List ℕ := [33587854, 33522325, 33522332, 33588106, 33522599, 33522606, 33523018, 33588583, 33588590, 33687335, 33688028, 33524622, 33590165, 33590172, 33526989, 33526998, 33461471, 33527619, 33625959, 33528775, 33627100, 33594829, 33594838, 33660383, 33531779, 33630119, 33532877, 33532886, 33467359, 33533383, 33631708, 33602445, 33602454, 33667999]
def certRow_50 : List ℕ := [33686276, 33424197, 33523084, 33523095, 33523102, 33523149, 33523158, 33588703, 33523597, 33523606, 33589151, 33589196, 33589207, 33589214, 33531652, 33629965, 33597253, 33630028, 33597843, 33466789, 33597879, 33598419, 33467365, 33598455, 33536467, 33667557, 33536503, 33602451, 33471397, 33602487, 33541572, 33639885, 33611205, 33643980]
def certRow_51 : List ℕ := [33588047, 33522516, 33588061, 33588173, 33588182, 33522655, 33686788, 33424774, 33589069, 33589078, 33523551, 33523663, 33589204, 33523677, 33593092, 33494806, 33527686, 33494932, 33528139, 33462630, 33528175, 33594827, 33660390, 33594863, 33601995, 33667558, 33602031, 33536907, 33471398, 33536943, 33606596, 33508310, 33611206, 33643988]
def certRow_52 : List ℕ := [33588046, 33522517, 33522524, 33588109, 33588118, 33522591, 33523021, 33523030, 33588575, 33588622, 33523093, 33523100, 33687300, 33687516, 33527044, 33494303, 33592775, 33494492, 33593674, 33659239, 33528174, 33529290, 33463783, 33594862, 33597834, 33663399, 33532334, 33598410, 33663975, 33532910, 33606532, 33639327, 33545671, 33643996]
def certRow_53 : List ℕ := [33522447, 33587988, 33522461, 33522636, 33522647, 33522654, 33588492, 33588503, 33588510, 33523151, 33588692, 33523165, 33425221, 33687430, 33592645, 33625438, 33527174, 33625501, 33528138, 33593703, 33462638, 33594826, 33529319, 33660398, 33597834, 33532327, 33663406, 33598410, 33532903, 33663982, 33606597, 33639390, 33541574, 33639901]
def certRow_54 : List ℕ := [33522446, 33587989, 33587996, 33522572, 33522583, 33522590, 33686853, 33686997, 33589004, 33589015, 33589022, 33523598, 33589141, 33589148, 33593157, 33625943, 33527751, 33626069, 33528139, 33593702, 33659247, 33594827, 33529318, 33463791, 33536459, 33602022, 33667567, 33602443, 33536934, 33471407, 33606533, 33639319, 33607111, 33508821]
def certRow_55 : List ℕ := [33686415, 33686471, 33522958, 33588501, 33588508, 33523023, 33588564, 33523037, 33523471, 33589012, 33523485, 33589070, 33523541, 33523548, 33597318, 33499023, 33531847, 33499086, 33532307, 33532325, 33663415, 33532883, 33532901, 33663991, 33536467, 33536485, 33667575, 33602451, 33602469, 33471415, 33606534, 33508239, 33541063, 33508302]

def certListN (m : ℕ) : List ℕ :=
  match m with
  | 0 => certRow_0
  | 1 => certRow_1
  | 2 => certRow_2
  | 3 => certRow_3
  | 4 => certRow_4
  | 5 => certRow_5
  | 6 => certRow_6
  | 7 => certRow_7
  | 8 => certRow_8
  | 9 => certRow_9
  | 10 => certRow_10
  | 11 => certRow_11
  | 12 => certRow_12
  | 13 => certRow_13
  | 14 => certRow_14
  | 15 => certRow_15
  | 16 => certRow_16
  | 17 => certRow_17
  | 18 => certRow_18
  | 19 => certRow_19
  | 20 => certRow_20
  | 21 => certRow_21
  | 22 => certRow_22
  | 23 => certRow_23
  | 24 => certRow_24
  | 25 => certRow_25
  | 26 => certRow_26
  | 27 => certRow_27
  | 28 => certRow_28
  | 29 => certRow_29
  | 30 => certRow_30
  | 31 => certRow_31
  | 32 => certRow_32
  | 33 => certRow_33
  | 34 => certRow_34
  | 35 => certRow_35
  | 36 => certRow_36
  | 37 => certRow_37
  | 38 => certRow_38
  | 39 => certRow_39
  | 40 => certRow_40
  | 41 => certRow_41
  | 42 => certRow_42
  | 43 => certRow_43
  | 44 => certRow_44
  | 45 => certRow_45
  | 46 => certRow_46
  | 47 => certRow_47
  | 48 => certRow_48
  | 49 => certRow_49
  | 50 => certRow_50
  | 51 => certRow_51
  | 52 => certRow_52
  | 53 => certRow_53
  | 54 => certRow_54
  | 55 => certRow_55
  | _ => []

def certList (m : Fin 56) : List ℕ := certListN m.1

def decWN (code : ℕ) : ℤ := Int.subNatNat (Nat.div code 32768) 1024
def decQN (code : ℕ) : ℕ := Nat.mod (Nat.div code 4096) 8
def decIN (code : ℕ) : ℕ := Nat.mod (Nat.div code 512) 8
def decJN (code : ℕ) : ℕ := Nat.mod (Nat.div code 64) 8
def decKN (code : ℕ) : ℕ := Nat.mod (Nat.div code 8) 8
def decLN (code : ℕ) : ℕ := Nat.mod code 8

def decW (code : ℕ) : ℤ := decWN code
def decQ (code : ℕ) : Fin 8 := ⟨decQN code, Nat.mod_lt _ (by decide)⟩
def decI (code : ℕ) : Fin 8 := ⟨decIN code, Nat.mod_lt _ (by decide)⟩
def decJ (code : ℕ) : Fin 8 := ⟨decJN code, Nat.mod_lt _ (by decide)⟩
def decK (code : ℕ) : Fin 8 := ⟨decKN code, Nat.mod_lt _ (by decide)⟩
def decL (code : ℕ) : Fin 8 := ⟨decLN code, Nat.mod_lt _ (by decide)⟩

def bCoeffN (m q' q i j k l : ℕ) : ℤ :=
  Int.add
    (Int.add
      (cond (Nat.beq q' q) (T56N m i j k l) (Int.ofNat 0))
      (cond (Nat.beq q' i) (T56N m j q k l) (Int.ofNat 0)))
    (cond (Nat.beq q' j) (T56N m q i k l) (Int.ofNat 0))

def bCoeff (m : Fin 56) (q' q i j k l : Fin 8) : ℤ :=
  (if q' = q then T56 m i j k l else 0) +
  (if q' = i then T56 m j q k l else 0) +
  (if q' = j then T56 m q i k l else 0)

lemma bCoeff_eq_N (m : Fin 56) (q' q i j k l : Fin 8) :
    bCoeff m q' q i j k l = bCoeffN m.1 q'.1 q.1 i.1 j.1 k.1 l.1 := by
  change bCoeff m q' q i j k l =
    (cond (Nat.beq q'.1 q.1) (T56N m.1 i.1 j.1 k.1 l.1) 0) +
    (cond (Nat.beq q'.1 i.1) (T56N m.1 j.1 q.1 k.1 l.1) 0) +
    (cond (Nat.beq q'.1 j.1) (T56N m.1 q.1 i.1 k.1 l.1) 0)
  dsimp only [bCoeff, T56]
  rw [cond_beq_fin q' q, cond_beq_fin q' i, cond_beq_fin q' j]

def certEvalN (L : List ℕ) (q' m : ℕ) : ℤ :=
  isum (L.map fun c => Int.mul (decWN c) (bCoeffN m q' (decQN c) (decIN c) (decJN c) (decKN c) (decLN c)))

def certEval (L : List ℕ) (q' : Fin 8) (m : Fin 56) : ℤ :=
  (L.map fun c => decW c * bCoeff m q' (decQ c) (decI c) (decJ c) (decK c) (decL c)).sum

lemma certEval_eq_N (L : List ℕ) (q' : Fin 8) (m : Fin 56) :
    certEval L q' m = certEvalN L q'.1 m.1 := by
  dsimp only [certEval, certEvalN]
  rw [isum_eq]
  exact congrArg List.sum (congrArg (fun f => List.map f L) (funext fun c =>
    congrArg (decWN c * ·) (bCoeff_eq_N m q' (decQ c) (decI c) (decJ c) (decK c) (decL c))))

def certOkN (m0 : ℕ) : Bool :=
  (List.range 8).all fun q' =>
    (List.range 56).all fun m =>
      ibeq (certEvalN (certListN m0) q' m)
        (cond (Bool.and (Nat.beq q' 0) (Nat.beq m m0)) (certDenN m0) 0)

private theorem certOkN_chunk_0 : (certOkN 0 && certOkN 1 && certOkN 2 && certOkN 3) = true := by
  decide +kernel
private theorem certOkN_chunk_1 : (certOkN 4 && certOkN 5 && certOkN 6 && certOkN 7) = true := by
  decide +kernel
private theorem certOkN_chunk_2 : (certOkN 8 && certOkN 9 && certOkN 10 && certOkN 11) = true := by
  decide +kernel
private theorem certOkN_chunk_3 : (certOkN 12 && certOkN 13 && certOkN 14 && certOkN 15) = true := by
  decide +kernel
private theorem certOkN_chunk_4 : (certOkN 16 && certOkN 17 && certOkN 18 && certOkN 19) = true := by
  decide +kernel
private theorem certOkN_chunk_5 : (certOkN 20 && certOkN 21 && certOkN 22 && certOkN 23) = true := by
  decide +kernel
private theorem certOkN_chunk_6 : (certOkN 24 && certOkN 25 && certOkN 26 && certOkN 27) = true := by
  decide +kernel
private theorem certOkN_chunk_7 : (certOkN 28 && certOkN 29 && certOkN 30 && certOkN 31) = true := by
  decide +kernel
private theorem certOkN_chunk_8 : (certOkN 32 && certOkN 33 && certOkN 34 && certOkN 35) = true := by
  decide +kernel
private theorem certOkN_chunk_9 : (certOkN 36 && certOkN 37 && certOkN 38 && certOkN 39) = true := by
  decide +kernel
private theorem certOkN_chunk_10 : (certOkN 40 && certOkN 41 && certOkN 42 && certOkN 43) = true := by
  decide +kernel
private theorem certOkN_chunk_11 : (certOkN 44 && certOkN 45 && certOkN 46 && certOkN 47) = true := by
  decide +kernel
private theorem certOkN_chunk_12 : (certOkN 48 && certOkN 49 && certOkN 50 && certOkN 51) = true := by
  decide +kernel
private theorem certOkN_chunk_13 : (certOkN 52 && certOkN 53 && certOkN 54 && certOkN 55) = true := by
  decide +kernel

lemma certEval_all (m0 : Fin 56) (q' : Fin 8) (m : Fin 56) :
    certEval (certList m0) q' m = if q' = 0 ∧ m = m0 then certDen m0 else 0 := by
  have hc : certOkN m0.1 = true := by
    fin_cases m0
    · have h := certOkN_chunk_0; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_0; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_0; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_0; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_1; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_1; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_1; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_1; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_2; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_2; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_2; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_2; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_3; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_3; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_3; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_3; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_4; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_4; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_4; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_4; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_5; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_5; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_5; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_5; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_6; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_6; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_6; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_6; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_7; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_7; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_7; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_7; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_8; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_8; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_8; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_8; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_9; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_9; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_9; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_9; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_10; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_10; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_10; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_10; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_11; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_11; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_11; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_11; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_12; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_12; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_12; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_12; simp only [Bool.and_eq_true] at h; exact h.2
    · have h := certOkN_chunk_13; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    · have h := certOkN_chunk_13; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    · have h := certOkN_chunk_13; simp only [Bool.and_eq_true] at h; exact h.1.2
    · have h := certOkN_chunk_13; simp only [Bool.and_eq_true] at h; exact h.2
  have h1 := of_rangeAll hc q'
  have h2 := of_rangeAll h1 m
  have heq := ibeq_eq_true h2
  rw [certEval_eq_N, show certList m0 = certListN m0.1 from rfl, heq]
  exact cond_and_beq_fin q' (0 : Fin 8) m m0 (certDen m0)

end IntegerBasisAndCerts

section AlgebraicProof

def phi1 (J0 Aq : M8) (i j k l : Fin 8) : ℝ :=
  (J0 * Aq - Aq * J0) i l * J0 j k + J0 i l * (J0 * Aq - Aq * J0) j k -
    ((J0 * Aq - Aq * J0) j l * J0 i k + J0 j l * (J0 * Aq - Aq * J0) i k) -
    2 * ((J0 * Aq - Aq * J0) i j * J0 k l + J0 i j * (J0 * Aq - Aq * J0) k l)

lemma phi1_neg (J0 Aq : M8) (i j k l : Fin 8) :
    phi1 (-J0) Aq i j k l = phi1 J0 Aq i j k l := by
  simp only [phi1, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_apply, Matrix.neg_apply]
  ring

lemma phi1_zero (J0 : M8) (i j k l : Fin 8) : phi1 J0 0 i j k l = 0 := by
  simp [phi1]

lemma phi1_add (J0 Aq Bq : M8) (i j k l : Fin 8) :
    phi1 J0 (Aq + Bq) i j k l = phi1 J0 Aq i j k l + phi1 J0 Bq i j k l := by
  simp only [phi1, Matrix.mul_add, Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply]
  ring

lemma phi1_smul (J0 : M8) (t : ℝ) (Aq : M8) (i j k l : Fin 8) :
    phi1 J0 (t • Aq) i j k l = t * phi1 J0 Aq i j k l := by
  simp only [phi1, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

lemma phi1_sum {α : Type} (S : Finset α) (J0 : M8) (f : α → M8) (i j k l : Fin 8) :
    phi1 J0 (∑ x ∈ S, f x) i j k l = ∑ x ∈ S, phi1 J0 (f x) i j k l := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phi1_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, phi1_add, ih]

noncomputable def Br (a : Fin 28) : M8 :=
  Matrix.of fun i j => (BzEntry a i j : ℝ)

def tau (a : Fin 28) (M : M8) : ℝ :=
  ∑ u : Fin 8, ∑ v : Fin 8, (BzEntry a u v : ℝ) * M u v

lemma sum2_ite_eq (f : Fin 8 → Fin 8 → ℝ) (i j : Fin 8) :
    (∑ u : Fin 8, ∑ v : Fin 8, f u v * (if u = i ∧ v = j then (4 : ℝ) else 0)) = 4 * f i j := by
  have h1 : ∀ u v : Fin 8, f u v * (if u = i ∧ v = j then (4 : ℝ) else 0) =
      if u = i then (if v = j then 4 * f u v else 0) else 0 := by
    intro u v
    by_cases hu : u = i <;> by_cases hv : v = j <;> simp [hu, hv, mul_comm]
  simp only [h1]
  have h2 : ∀ u : Fin 8,
      (∑ v : Fin 8, if u = i then (if v = j then 4 * f u v else 0) else 0) =
      if u = i then 4 * f u j else 0 := by
    intro u
    by_cases hu : u = i <;> simp [hu]
  simp [h2]

lemma skew_expand {M : M8} (hM : M.transpose = -M) :
    (8 : ℝ) • M = ∑ a : Fin 28, tau a M • Br a := by
  have hskew : ∀ i j : Fin 8, M j i = -M i j := by
    intro i j
    have h := congrFun (congrFun hM i) j
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Br, Matrix.of_apply, tau]
  have h1 : ∑ a : Fin 28, (∑ u : Fin 8, ∑ v : Fin 8, (BzEntry a u v : ℝ) * M u v) * (BzEntry a i j : ℝ) =
      ∑ u : Fin 8, ∑ v : Fin 8, M u v * (∑ a : Fin 28, ((BzEntry a u v * BzEntry a i j : ℤ) : ℝ)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, Int.cast_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h1]
  have h2 : ∀ u v : Fin 8, (∑ a : Fin 28, ((BzEntry a u v * BzEntry a i j : ℤ) : ℝ)) =
      (if u = i ∧ v = j then (4 : ℝ) else 0) - (if u = j ∧ v = i then (4 : ℝ) else 0) := by
    intro u v
    rw [← Int.cast_sum, basisOrth_all u v i j]
    push_cast
    split_ifs <;> norm_num
  simp only [h2, mul_sub, Finset.sum_sub_distrib]
  rw [sum2_ite_eq M i j, sum2_ite_eq M j i, hskew i j]
  ring

lemma comm_Br_apply (r : Fin 7) (a : Fin 28) (i l : Fin 8) :
    (Lr r * Br a - Br a * Lr r) i l = (KzEntry r a i l : ℝ) := by
  rw [Matrix.sub_apply, Lr_mul_apply, mul_Lr_apply]
  simp only [KzEntry, Br, Matrix.of_apply, Int.cast_add, Int.cast_mul]
  ring

lemma mul_Lr_entry (r : Fin 7) (u v : Fin 8) (z : ℤ) :
    (z : ℝ) * Lr r u v = ((if v = piPerm r u then sigSign r u * z else 0 : ℤ) : ℝ) := by
  rw [Lr_apply]
  by_cases h : v = piPerm r u <;> simp [h, mul_comm]

lemma Lr_entry_mul (r : Fin 7) (u v : Fin 8) (z : ℤ) :
    Lr r u v * (z : ℝ) = ((if v = piPerm r u then sigSign r u * z else 0 : ℤ) : ℝ) := by
  rw [mul_comm, mul_Lr_entry]

lemma phi1_Br (r : Fin 7) (a : Fin 28) (i j k l : Fin 8) :
    phi1 (Lr r) (Br a) i j k l = (Mz r a i j k l : ℝ) := by
  dsimp only [phi1, Mz]
  simp only [comm_Br_apply, mul_Lr_entry, Lr_entry_mul]
  push_cast
  ring

lemma D_Lr_expand (c : Fin 7 → ℝ) (A : Fin 8 → M8)
    (D : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hA : ∀ q, (A q).transpose = -A q)
    (hD : ∀ q i j k l, D q i j k l = ∑ r : Fin 7, c r * phi1 (Lr r) (A q) i j k l)
    (q i j k l : Fin 8) :
    8 * D q i j k l =
      ∑ m : Fin 56, (T56 m i j k l : ℝ) *
        ((∑ r : Fin 7, (varC m r : ℝ) * c r) * tau (varA m) (A q)) := by
  have step1 : ∀ r : Fin 7, 8 * (c r * phi1 (Lr r) (A q) i j k l) =
      c r * phi1 (Lr r) ((8 : ℝ) • A q) i j k l := by
    intro r
    rw [phi1_smul]
    ring
  have step2 : ∀ r : Fin 7, ∀ a : Fin 28, (Mz r a i j k l : ℝ) =
      ∑ m : Fin 56, if varA m = a then (varC m r : ℝ) * (T56 m i j k l : ℝ) else 0 := by
    intro r a
    rw [mzDecomp_all r a i j k l, Int.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : varA m = a <;> simp [h, Int.cast_mul]
  have step3 : ∀ r : Fin 7,
      (∑ a : Fin 28, tau a (A q) * ∑ m : Fin 56,
        if varA m = a then (varC m r : ℝ) * (T56 m i j k l : ℝ) else 0) =
      ∑ m : Fin 56, tau (varA m) (A q) * ((varC m r : ℝ) * (T56 m i j k l : ℝ)) := by
    intro r
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : ∀ a : Fin 28,
        tau a (A q) * (if varA m = a then (varC m r : ℝ) * (T56 m i j k l : ℝ) else 0) =
        if varA m = a then tau a (A q) * ((varC m r : ℝ) * (T56 m i j k l : ℝ)) else 0 := by
      intro a
      by_cases h : varA m = a <;> simp [h]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h_mid : (∑ r : Fin 7, c r * phi1 (Lr r) ((8 : ℝ) • A q) i j k l) =
      ∑ r : Fin 7, c r * ∑ m : Fin 56,
        tau (varA m) (A q) * ((varC m r : ℝ) * (T56 m i j k l : ℝ)) := by
    refine Finset.sum_congr rfl fun r _ => congrArg (c r * ·) ?_
    rw [skew_expand (hA q), phi1_sum]
    have ha_eq : (∑ a : Fin 28, phi1 (Lr r) (tau a (A q) • Br a) i j k l) =
        ∑ a : Fin 28, tau a (A q) * ∑ m : Fin 56,
          if varA m = a then (varC m r : ℝ) * (T56 m i j k l : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [phi1_smul, phi1_Br, step2 r a]
    rw [ha_eq]
    exact step3 r
  calc 8 * D q i j k l
      = ∑ r : Fin 7, c r * phi1 (Lr r) ((8 : ℝ) • A q) i j k l := by
          rw [hD, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => step1 r
    _ = ∑ r : Fin 7, ∑ m : Fin 56,
          c r * (tau (varA m) (A q) * ((varC m r : ℝ) * (T56 m i j k l : ℝ))) := by
          rw [h_mid]
          exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    _ = ∑ m : Fin 56, ∑ r : Fin 7,
          c r * (tau (varA m) (A q) * ((varC m r : ℝ) * (T56 m i j k l : ℝ))) :=
          Finset.sum_comm
    _ = ∑ m : Fin 56, (T56 m i j k l : ℝ) *
          ((∑ r : Fin 7, (varC m r : ℝ) * c r) * tau (varA m) (A q)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring

lemma cast_ite_zero (P : Prop) [Decidable P] (z : ℤ) :
    ((if P then z else 0 : ℤ) : ℝ) = if P then (z : ℝ) else 0 := by
  by_cases h : P <;> simp [h]

lemma list_cert_sum (L : List ℕ) (V : Fin 8 → Fin 56 → ℝ) :
    (L.map fun c => (decW c : ℝ) *
      ∑ q' : Fin 8, ∑ m : Fin 56,
        (bCoeff m q' (decQ c) (decI c) (decJ c) (decK c) (decL c) : ℝ) * V q' m).sum =
    ∑ q' : Fin 8, ∑ m : Fin 56, (certEval L q' m : ℝ) * V q' m := by
  induction L with
  | nil =>
    simp [certEval]
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, certEval, Int.cast_add, Int.cast_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun m _ => by ring

lemma list_map_zero_sum {α : Type} (L : List α) : (L.map fun _ => (0 : ℝ)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons _ tl ih => rw [List.map_cons, List.sum_cons, ih, add_zero]

lemma Lr_zero_at_0 (c : Fin 7 → ℝ) (A : Fin 8 → M8)
    (D : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hA : ∀ q, (A q).transpose = -A q)
    (hD : ∀ q i j k l, D q i j k l = ∑ r : Fin 7, c r * phi1 (Lr r) (A q) i j k l)
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) :
    ∀ i j k l : Fin 8, D 0 i j k l = 0 := by
  let V : Fin 8 → Fin 56 → ℝ :=
    fun q m => (∑ r : Fin 7, (varC m r : ℝ) * c r) * tau (varA m) (A q)
  have hD8 : ∀ q i j k l : Fin 8, 8 * D q i j k l =
      ∑ q' : Fin 8, ∑ m : Fin 56, (if q' = q then (T56 m i j k l : ℝ) else 0) * V q' m := by
    intro q i j k l
    rw [D_Lr_expand c A D hA hD q i j k l]
    have hq : ∀ f : Fin 8 → ℝ, f q = ∑ q' : Fin 8, if q' = q then f q' else 0 := by
      intro f
      rw [Finset.sum_ite_eq' Finset.univ q f, if_pos (Finset.mem_univ q)]
    rw [hq (fun q' => ∑ m : Fin 56, (T56 m i j k l : ℝ) * V q' m)]
    refine Finset.sum_congr rfl fun q' _ => ?_
    by_cases h : q' = q <;> simp [h]
  have hB8 : ∀ q i j k l : Fin 8,
      ∑ q' : Fin 8, ∑ m : Fin 56, (bCoeff m q' q i j k l : ℝ) * V q' m = 0 := by
    intro q i j k l
    have h0 : 8 * D q i j k l + 8 * D i j q k l + 8 * D j q i k l = 0 := by
      linear_combination 8 * hB q i j k l
    rw [hD8, hD8, hD8] at h0
    rw [← h0]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [bCoeff, Int.cast_add, cast_ite_zero]
    ring
  have hV0 : ∀ m0 : Fin 56, V 0 m0 = 0 := by
    intro m0
    have hden_pos : (0 : ℤ) < certDen m0 := certDen_pos m0
    have hden_ne : (certDen m0 : ℝ) ≠ 0 := by
      exact_mod_cast hden_pos.ne'
    have heval : ∀ q' : Fin 8, ∀ m : Fin 56,
        (certEval (certList m0) q' m : ℝ) =
          if q' = 0 ∧ m = m0 then (certDen m0 : ℝ) else 0 := by
      intro q' m
      rw [certEval_all m0 q' m]
      by_cases h : q' = 0 ∧ m = m0 <;> simp [h]
    have hzero : ((certList m0).map fun c => (decW c : ℝ) *
        ∑ q' : Fin 8, ∑ m : Fin 56,
          (bCoeff m q' (decQ c) (decI c) (decJ c) (decK c) (decL c) : ℝ) * V q' m).sum = 0 := by
      have hfn : (fun c : ℕ =>
          (decW c : ℝ) * ∑ q' : Fin 8, ∑ m : Fin 56,
            (bCoeff m q' (decQ c) (decI c) (decJ c) (decK c) (decL c) : ℝ) * V q' m) =
          fun _ => 0 := by
        funext c
        rw [hB8, mul_zero]
      rw [hfn]
      exact list_map_zero_sum (certList m0)
    rw [list_cert_sum] at hzero
    simp only [heval] at hzero
    have hcollapse : (∑ q' : Fin 8, ∑ m : Fin 56,
        (if q' = 0 ∧ m = m0 then (certDen m0 : ℝ) else 0) * V q' m) =
        (certDen m0 : ℝ) * V 0 m0 := by
      have h1 : ∀ q' : Fin 8, ∀ m : Fin 56,
          (if q' = 0 ∧ m = m0 then (certDen m0 : ℝ) else 0) * V q' m =
          if q' = 0 then (if m = m0 then (certDen m0 : ℝ) * V q' m else 0) else 0 := by
        intro q' m
        by_cases hq' : q' = 0 <;> by_cases hm : m = m0 <;> simp [hq', hm]
      simp only [h1]
      have h2 : ∀ q' : Fin 8,
          (∑ m : Fin 56, if q' = 0 then (if m = m0 then (certDen m0 : ℝ) * V q' m else 0) else 0) =
          if q' = 0 then (certDen m0 : ℝ) * V q' m0 else 0 := by
        intro q'
        by_cases hq' : q' = 0 <;> simp [hq']
      simp [h2]
    rw [hcollapse] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left hden_ne
  intro i j k l
  have h0 := D_Lr_expand c A D hA hD 0 i j k l
  change 8 * D 0 i j k l = ∑ m : Fin 56, (T56 m i j k l : ℝ) * V 0 m at h0
  simp only [hV0, mul_zero, Finset.sum_const_zero] at h0
  linarith

lemma conj_apply (U M : M8) (u v : Fin 8) :
    (U.transpose * M * U) u v = ∑ a : Fin 8, ∑ d : Fin 8, U a u * U d v * M a d := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring

lemma mul_sum2 (f g : Fin 8 → Fin 8 → ℝ) :
    (∑ x : Fin 8, ∑ y : Fin 8, f x y) * (∑ z : Fin 8, ∑ w : Fin 8, g z w) =
      ∑ x : Fin 8, ∑ y : Fin 8, ∑ z : Fin 8, ∑ w : Fin 8, f x y * g z w := by
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.mul_sum]

lemma phi1_conj {U J0 Aq : M8} (hUUt : U * U.transpose = 1) (i j k l : Fin 8) :
    phi1 (U.transpose * J0 * U) (U.transpose * Aq * U) i j k l =
      ∑ a : Fin 8, ∑ b : Fin 8, ∑ r : Fin 8, ∑ d : Fin 8,
        U a i * U b j * U r k * U d l * phi1 J0 Aq a b r d := by
  have hcomm : (U.transpose * J0 * U) * (U.transpose * Aq * U) -
      (U.transpose * Aq * U) * (U.transpose * J0 * U) =
      U.transpose * (J0 * Aq - Aq * J0) * U := by
    have e1 : (U.transpose * J0 * U) * (U.transpose * Aq * U) =
        U.transpose * (J0 * Aq) * U := by
      calc (U.transpose * J0 * U) * (U.transpose * Aq * U)
          = U.transpose * J0 * (U * U.transpose) * Aq * U := by simp only [Matrix.mul_assoc]
        _ = U.transpose * (J0 * Aq) * U := by
            rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have e2 : (U.transpose * Aq * U) * (U.transpose * J0 * U) =
        U.transpose * (Aq * J0) * U := by
      calc (U.transpose * Aq * U) * (U.transpose * J0 * U)
          = U.transpose * Aq * (U * U.transpose) * J0 * U := by simp only [Matrix.mul_assoc]
        _ = U.transpose * (Aq * J0) * U := by
            rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e1, e2]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  let K : M8 := J0 * Aq - Aq * J0
  have hK : (U.transpose * J0 * U) * (U.transpose * Aq * U) -
      (U.transpose * Aq * U) * (U.transpose * J0 * U) = U.transpose * K * U := hcomm
  dsimp only [phi1]
  rw [hK]
  have p1 : ∀ M N : M8, (U.transpose * M * U) i l * (U.transpose * N * U) j k =
      ∑ a, ∑ b, ∑ r, ∑ d, U a i * U b j * U r k * U d l * (M a d * N b r) := by
    intro M N
    rw [conj_apply, conj_apply, mul_sum2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => by ring
  have p2 : ∀ M N : M8, (U.transpose * M * U) j l * (U.transpose * N * U) i k =
      ∑ a, ∑ b, ∑ r, ∑ d, U a i * U b j * U r k * U d l * (M b d * N a r) := by
    intro M N
    rw [conj_apply, conj_apply, mul_sum2]
    have s1 : (∑ b, ∑ d, ∑ a, ∑ r, (U b j * U d l * M b d) * (U a i * U r k * N a r)) =
        ∑ b, ∑ a, ∑ d, ∑ r, (U b j * U d l * M b d) * (U a i * U r k * N a r) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [s1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => by ring
  have p3 : ∀ M N : M8, (U.transpose * M * U) i j * (U.transpose * N * U) k l =
      ∑ a, ∑ b, ∑ r, ∑ d, U a i * U b j * U r k * U d l * (M a b * N r d) := by
    intro M N
    rw [conj_apply, conj_apply, mul_sum2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => by ring
  rw [p1 K J0, p1 J0 K, p2 K J0, p2 J0 K, p3 K J0, p3 J0 K]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => ?_
  dsimp only [K]
  ring

lemma sum7_swap (c : Fin 7 → ℝ) (w : Fin 8 → ℝ) (g : Fin 7 → Fin 8 → ℝ) :
    ∑ s : Fin 7, c s * (∑ x : Fin 8, w x * g s x) =
      ∑ x : Fin 8, w x * (∑ s : Fin 7, c s * g s x) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => by ring

lemma cyc_frame (E : M8) (Y : Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hY : ∀ u p q, Y u p q + Y p q u + Y q u p = 0) (v i j : Fin 8) :
    (∑ u, ∑ p, ∑ q, E u v * E p i * E q j * Y u p q) +
      (∑ u, ∑ p, ∑ q, E u i * E p j * E q v * Y u p q) +
      (∑ u, ∑ p, ∑ q, E u j * E p v * E q i * Y u p q) = 0 := by
  have r1 : ∀ f : Fin 8 → Fin 8 → Fin 8 → ℝ,
      ∑ u, ∑ p, ∑ q, f u p q = ∑ u, ∑ p, ∑ q, f p q u := by
    intro f
    calc ∑ u, ∑ p, ∑ q, f u p q = ∑ u, ∑ q, ∑ p, f u p q :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q, ∑ u, ∑ p, f u p q := Finset.sum_comm
  rw [r1 fun u p q => E u i * E p j * E q v * Y u p q,
    r1 fun u p q => E u j * E p v * E q i * Y u p q,
    r1 fun u p q => E p j * E q v * E u i * Y p q u]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
    linear_combination E u v * E p i * E q j * hY u p q

lemma orth_contract {U : M8} (hUUt : U * U.transpose = 1) (f : Fin 8 → ℝ) (i : Fin 8) :
    ∑ i' : Fin 8, U i i' * (∑ a : Fin 8, U a i' * f a) = f i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ a : Fin 8, ∑ i' : Fin 8, U i i' * (U a i' * f a) =
      ((U * U.transpose) i a) * f a := by
    intro a
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i' _ => by ring
  simp only [h1, hUUt, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma orth_zero {U : M8} (hUUt : U * U.transpose = 1) {f : Fin 8 → ℝ}
    (hf : ∀ i' : Fin 8, ∑ a : Fin 8, U a i' * f a = 0) (i : Fin 8) : f i = 0 := by
  rw [← orth_contract hUUt f i]
  simp only [hf, mul_zero, Finset.sum_const_zero]

lemma transport_col0 (c : Fin 7 → ℝ) (J : Fin 7 → M8) (A : Fin 8 → M8)
    (D : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ)
    (hA : ∀ q, (A q).transpose = -A q)
    (hD : ∀ q i j k l, D q i j k l = ∑ s : Fin 7, c s * phi1 (J s) (A q) i j k l)
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0)
    {U : M8} (hUUt : U * U.transpose = 1)
    (hJU : ∀ s : Fin 7, U.transpose * J s * U = Lr s ∨ U.transpose * J s * U = -Lr s) :
    ∀ i j k l : Fin 8, ∑ q : Fin 8, U q 0 * D q i j k l = 0 := by
  let A' : Fin 8 → M8 := fun q' => ∑ q : Fin 8, U q q' • (U.transpose * A q * U)
  let D' : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ :=
    fun q' i' j' k' l' =>
      ∑ q, U q q' * ∑ a, U a i' * ∑ b, U b j' * ∑ r, U r k' * ∑ d, U d l' * D q a b r d
  have hA' : ∀ q', (A' q').transpose = -A' q' := by
    intro q'
    ext i j
    simp only [A', Matrix.transpose_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hskew : (U.transpose * A q * U).transpose = -(U.transpose * A q * U) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA q,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have hij := congrFun (congrFun hskew i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
    rw [hij]
    ring
  have hD' : ∀ q' i' j' k' l',
      D' q' i' j' k' l' = ∑ s : Fin 7, c s * phi1 (Lr s) (A' q') i' j' k' l' := by
    intro q' i' j' k' l'
    have hs_eq : ∀ s : Fin 7, phi1 (Lr s) (A' q') i' j' k' l' =
        ∑ q, U q q' * (∑ a, U a i' * (∑ b, U b j' *
          (∑ r, U r k' * (∑ d, U d l' * phi1 (J s) (A q) a b r d)))) := by
      intro s
      have hL : phi1 (Lr s) (A' q') i' j' k' l' =
          phi1 (U.transpose * J s * U) (A' q') i' j' k' l' := by
        rcases hJU s with h | h
        · rw [h]
        · have hneg : Lr s = -(U.transpose * J s * U) := by rw [h, neg_neg]
          rw [hneg, phi1_neg]
      rw [hL]
      dsimp only [A']
      rw [phi1_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [phi1_smul, phi1_conj hUUt]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => by ring
    simp only [hs_eq]
    rw [sum7_swap c (fun q => U q q')]
    refine Finset.sum_congr rfl fun q _ => congrArg (U q q' * ·) ?_
    rw [sum7_swap c (fun a => U a i')]
    refine Finset.sum_congr rfl fun a _ => congrArg (U a i' * ·) ?_
    rw [sum7_swap c (fun b => U b j')]
    refine Finset.sum_congr rfl fun b _ => congrArg (U b j' * ·) ?_
    rw [sum7_swap c (fun r => U r k')]
    refine Finset.sum_congr rfl fun r _ => congrArg (U r k' * ·) ?_
    rw [sum7_swap c (fun d => U d l')]
    refine Finset.sum_congr rfl fun d _ => congrArg (U d l' * ·) ?_
    exact hD q a b r d
  have hB' : ∀ q' i' j' k' l',
      D' q' i' j' k' l' + D' i' j' q' k' l' + D' j' q' i' k' l' = 0 := by
    intro q' i' j' k' l'
    have key : ∀ v x y : Fin 8, D' v x y k' l' =
        ∑ q, ∑ a, ∑ b, U q v * U a x * U b y *
          (∑ r, ∑ d, U r k' * U d l' * D q a b r d) := by
      intro v x y
      dsimp only [D']
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun d _ => by ring
    rw [key, key, key]
    refine cyc_frame U (fun q a b => ∑ r, ∑ d, U r k' * U d l' * D q a b r d)
      (fun q a b => ?_) q' i' j'
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun d _ => by
      linear_combination U r k' * U d l' * hB q a b r d
  have h0 : ∀ i' j' k' l' : Fin 8, D' 0 i' j' k' l' = 0 :=
    Lr_zero_at_0 c A' D' hA' hD' hB'
  let G : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ :=
    fun a b r d => ∑ q : Fin 8, U q 0 * D q a b r d
  have hD0_eq : ∀ i' j' k' l' : Fin 8,
      ∑ a, U a i' * (∑ b, U b j' * (∑ r, U r k' * (∑ d, U d l' * G a b r d))) = 0 := by
    intro i' j' k' l'
    calc ∑ a, U a i' * (∑ b, U b j' * (∑ r, U r k' * (∑ d, U d l' * G a b r d)))
        = ∑ a, ∑ b, ∑ r, ∑ d, ∑ q,
            U q 0 * (U a i' * (U b j' * (U r k' * (U d l' * D q a b r d)))) := by
          dsimp only [G]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ a, ∑ b, ∑ r, ∑ q, ∑ d,
            U q 0 * (U a i' * (U b j' * (U r k' * (U d l' * D q a b r d)))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ q, ∑ r, ∑ d,
            U q 0 * (U a i' * (U b j' * (U r k' * (U d l' * D q a b r d)))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ q, ∑ b, ∑ r, ∑ d,
            U q 0 * (U a i' * (U b j' * (U r k' * (U d l' * D q a b r d)))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q, ∑ a, ∑ b, ∑ r, ∑ d,
            U q 0 * (U a i' * (U b j' * (U r k' * (U d l' * D q a b r d)))) :=
          Finset.sum_comm
      _ = D' 0 i' j' k' l' := by
          dsimp only [D']
          simp only [Finset.mul_sum]
      _ = 0 := h0 i' j' k' l'
  have c1 : ∀ i j' k' l', ∑ b, U b j' * (∑ r, U r k' * (∑ d, U d l' * G i b r d)) = 0 :=
    fun i j' k' l' => orth_zero hUUt (fun i' => hD0_eq i' j' k' l') i
  have c2 : ∀ i j k' l', ∑ r, U r k' * (∑ d, U d l' * G i j r d) = 0 :=
    fun i j k' l' => orth_zero hUUt (fun j' => c1 i j' k' l') j
  have c3 : ∀ i j k l', ∑ d, U d l' * G i j k d = 0 :=
    fun i j k l' => orth_zero hUUt (fun k' => c2 i j k' l') k
  exact fun i j k l => orth_zero hUUt (fun l' => c3 i j k l') l

lemma Lr_orth (m : Fin 7) :
    (Lr m).transpose * Lr m = 1 ∧ Lr m * (Lr m).transpose = 1 := by
  have h1 : (Lr m).transpose * Lr m = 1 := by
    rw [Lr_skew, Matrix.neg_mul, Lr_sq, neg_neg]
  exact ⟨h1, mul_eq_one_comm.1 h1⟩

lemma Lr_conj_Lr (m s : Fin 7) :
    (Lr m).transpose * Lr s * Lr m = Lr s ∨ (Lr m).transpose * Lr s * Lr m = -Lr s := by
  by_cases h : s = m
  · subst h
    refine Or.inl ?_
    rw [(Lr_orth s).1, Matrix.one_mul]
  · refine Or.inr ?_
    rw [Lr_skew m, Matrix.neg_mul, Lr_anti m s (Ne.symm h), neg_neg, Matrix.mul_assoc,
      Lr_sq m, Matrix.mul_neg, Matrix.mul_one]

theorem main : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro c J A D hJ1 hJ2 hJ3 hA hD hB q0 i j k l
  obtain ⟨U, hUtU, hUUt, hJU⟩ := exists_orth_Lr J hJ1 hJ2 hJ3
  have hD_phi : ∀ q a b r d, D q a b r d = ∑ s : Fin 7, c s * phi1 (J s) (A q) a b r d := hD
  have hcol_m : ∀ m : Fin 7, ∑ q : Fin 8, U q (piPerm m 0) * D q i j k l = 0 := by
    intro m
    let Um : M8 := U * Lr m
    have hUmUt : Um * Um.transpose = 1 := by
      calc (U * Lr m) * (U * Lr m).transpose
          = U * (Lr m * (Lr m).transpose) * U.transpose := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [(Lr_orth m).2, Matrix.mul_one, hUUt]
    have hJUm : ∀ s : Fin 7, Um.transpose * J s * Um = Lr s ∨ Um.transpose * J s * Um = -Lr s := by
      intro s
      have heq : Um.transpose * J s * Um = (Lr m).transpose * (U.transpose * J s * U) * Lr m := by
        simp only [Um, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [heq]
      rcases hJU s with hs | hs
      · rw [hs]
        exact Lr_conj_Lr m s
      · rw [hs]
        simp only [Matrix.mul_neg, Matrix.neg_mul]
        rcases Lr_conj_Lr m s with h | h <;> rw [h]
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _)
    have hm0 := transport_col0 c J A D hA hD_phi hB hUmUt hJUm i j k l
    have hmul : ∑ q : Fin 8, Um q 0 * D q i j k l =
        -(sigSign m 0 : ℝ) * ∑ q : Fin 8, U q (piPerm m 0) * D q i j k l := by
      dsimp only [Um]
      simp only [mul_Lr_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hmul] at hm0
    have hsig_ne : -(sigSign m 0 : ℝ) ≠ 0 := by
      fin_cases m <;> norm_num [sigSign]
    exact (mul_eq_zero.1 hm0).resolve_left hsig_ne
  have hcol_all : ∀ q' : Fin 8, ∑ q : Fin 8, U q q' * D q i j k l = 0 := by
    intro q'
    fin_cases q'
    · exact transport_col0 c J A D hA hD_phi hB hUUt hJU i j k l
    · exact hcol_m 0
    · exact hcol_m 1
    · exact hcol_m 2
    · exact hcol_m 3
    · exact hcol_m 4
    · exact hcol_m 5
    · exact hcol_m 6
  exact orth_zero hUUt hcol_all q0

end AlgebraicProof

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2.main
