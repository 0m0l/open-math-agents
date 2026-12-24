import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1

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

lemma case_m3 (J : Fin 3 → M8)
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (hq : ∀ s t r, s ≠ t → t ≠ r → s ≠ r → J s * J t ≠ J r ∧ J s * J t ≠ -J r) :
    ∃ (i : Fin 3 → Fin 7) (L : Fin 7 → M8),
      Function.Injective i ∧ (∀ s, L (i s) = J s) ∧
      (∀ s, (L s).transpose = -L s) ∧ (∀ s, L s * L s = -1) ∧
      (∀ s t, s ≠ t → L s * L t = -(L t * L s)) := by
  obtain ⟨hne_pos, hne_neg⟩ := hq 0 1 2 (by decide) (by decide) (by decide)
  let W := J 0 * J 1 * J 2
  obtain ⟨-, hWW, -, -, -⟩ := prod3_props (hJ1 0) (hJ1 1) (hJ1 2) (hJ2 0) (hJ2 1) (hJ2 2)
    (hJ3 0 1 (by decide)) (hJ3 0 2 (by decide)) (hJ3 1 2 (by decide))
  have hPp_ne : 1 + W ≠ 0 := by
    intro h
    have hW : W = -1 := by
      ext a b
      have := congrFun (congrFun h a) b
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.neg_apply] at this ⊢
      linarith
    have hmul := congrArg (fun M => M * J 2) hW
    dsimp only [W] at hmul
    rw [Matrix.mul_assoc (J 0 * J 1), hJ2 2, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
      Matrix.one_mul] at hmul
    exact hne_pos (neg_inj.1 hmul)
  have hPm_ne : 1 - W ≠ 0 := by
    intro h
    have hW : W = 1 := by
      ext a b
      have := congrFun (congrFun h a) b
      simp only [Matrix.sub_apply, Matrix.zero_apply] at this ⊢
      linarith
    have hmul := congrArg (fun M => M * J 2) hW
    dsimp only [W] at hmul
    rw [Matrix.mul_assoc (J 0 * J 1), hJ2 2, Matrix.mul_neg, Matrix.mul_one,
      Matrix.one_mul] at hmul
    exact hne_neg (neg_eq_iff_eq_neg.1 hmul)
  obtain ⟨up, hup, hup_mul⟩ := exists_unit_of_mul hPp_ne
  have hWp : W *ᵥ up = up := (hup_mul W).1 (by rw [Matrix.mul_add, Matrix.mul_one, hWW, add_comm])
  obtain ⟨um, hum, hum_mul⟩ := exists_unit_of_mul hPm_ne
  have hWm : W *ᵥ um = -um := (hum_mul W).2 (by
    rw [Matrix.mul_sub, Matrix.mul_one, hWW]
    ext a b
    simp only [Matrix.sub_apply, Matrix.neg_apply]
    ring)
  obtain ⟨hBtB, hBBt, h0B, h1B, h2B⟩ := basis_orth_and_J012 (hJ1 0) (hJ1 1) (hJ1 2)
    (hJ2 0) (hJ2 1) (hJ2 2) (hJ3 0 1 (by decide)) (hJ3 0 2 (by decide)) (hJ3 1 2 (by decide))
    hup hum hWp hWm
  let B := mkBasis (J 0) (J 1) up um
  obtain ⟨hL1, hL2, hL3⟩ := conj_clifford hBtB hBBt Lr_skew Lr_sq Lr_anti
  refine ⟨fun s => ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩, fun r => B * Lr r * B.transpose,
    emb_inj (by omega), ?_, hL1, hL2, hL3⟩
  intro s
  fin_cases s
  · exact conj_recover hBBt h0B
  · exact conj_recover hBBt h1B
  · exact conj_recover hBBt h2B

lemma case_m4 (J : Fin 4 → M8)
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) :
    ∃ (i : Fin 4 → Fin 7) (L : Fin 7 → M8),
      Function.Injective i ∧ (∀ s, L (i s) = J s) ∧
      (∀ s, (L s).transpose = -L s) ∧ (∀ s, L s * L s = -1) ∧
      (∀ s t, s ≠ t → L s * L t = -(L t * L s)) := by
  let W := J 0 * J 1 * J 2
  obtain ⟨-, hWW, -, -, -⟩ := prod3_props (hJ1 0) (hJ1 1) (hJ1 2) (hJ2 0) (hJ2 1) (hJ2 2)
    (hJ3 0 1 (by decide)) (hJ3 0 2 (by decide)) (hJ3 1 2 (by decide))
  have hWJ3 : W * J 3 = -(J 3 * W) :=
    prod3_anticomm (hJ3 0 3 (by decide)) (hJ3 1 3 (by decide)) (hJ3 2 3 (by decide))
  have hPp_ne : 1 + W ≠ 0 := one_add_W_ne_zero_of_anti (hJ2 3) hWJ3
  obtain ⟨up, hup, hup_mul⟩ := exists_unit_of_mul hPp_ne
  have hWp : W *ᵥ up = up := (hup_mul W).1 (by rw [Matrix.mul_add, Matrix.mul_one, hWW, add_comm])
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
  obtain ⟨hL1, hL2, hL3⟩ := conj_clifford hBtB hBBt Lr_skew Lr_sq Lr_anti
  refine ⟨fun s => ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩, fun r => B * Lr r * B.transpose,
    emb_inj (by omega), ?_, hL1, hL2, hL3⟩
  intro s
  fin_cases s
  · exact conj_recover hBBt h0B
  · exact conj_recover hBBt h1B
  · exact conj_recover hBBt h2B
  · exact conj_recover hBBt h3B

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

lemma case_m5 (J : Fin 5 → M8)
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) :
    ∃ (i : Fin 5 → Fin 7) (L : Fin 7 → M8),
      Function.Injective i ∧ (∀ s, L (i s) = J s) ∧
      (∀ s, (L s).transpose = -L s) ∧ (∀ s, L s * L s = -1) ∧
      (∀ s t, s ≠ t → L s * L t = -(L t * L s)) := by
  obtain ⟨B, hBtB, hBBt, hJB⟩ := conj_five_basis J hJ1 hJ2 hJ3
  obtain ⟨hL1, hL2, hL3⟩ := conj_clifford hBtB hBBt Lr_skew Lr_sq Lr_anti
  refine ⟨fun s => ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩, fun r => B * Lr r * B.transpose,
    emb_inj (by omega), fun s => conj_recover hBBt (hJB s),
    hL1, hL2, hL3⟩

lemma case_m6 (J : Fin 6 → M8)
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) :
    ∃ (i : Fin 6 → Fin 7) (L : Fin 7 → M8),
      Function.Injective i ∧ (∀ s, L (i s) = J s) ∧
      (∀ s, (L s).transpose = -L s) ∧ (∀ s, L s * L s = -1) ∧
      (∀ s t, s ≠ t → L s * L t = -(L t * L s)) := by
  let J5 : Fin 5 → M8 := fun s => J ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩
  obtain ⟨B, hBtB, hBBt, hJB⟩ := conj_five_basis J5
    (fun s => hJ1 ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩)
    (fun s => hJ2 ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩)
    (fun s t h => hJ3 _ _ (sub_ne (by omega) h))
  let X5 : M8 := B.transpose * J 5 * B
  have hX5_0 := pull_back_Lr (s := 0) hBtB hBBt (hJB 0) (hJ3 5 0 (by decide))
  have hX5_1 := pull_back_Lr (s := 1) hBtB hBBt (hJB 1) (hJ3 5 1 (by decide))
  have hX5_2 := pull_back_Lr (s := 2) hBtB hBBt (hJB 2) (hJ3 5 2 (by decide))
  have hX5_3 := pull_back_Lr (s := 3) hBtB hBBt (hJB 3) (hJ3 5 3 (by decide))
  have hX5_4 := pull_back_Lr (s := 4) hBtB hBBt (hJB 4) (hJ3 5 4 (by decide))
  have hX5_eq : X5 = (-X5 0 6) • Lr 5 + (X5 0 7) • Lr 6 :=
    anticomm_five hX5_0 hX5_1 hX5_2 hX5_3 hX5_4
  let u : ℝ := -X5 0 6
  let v : ℝ := X5 0 7
  have hX5_sq : X5 * X5 = -1 := pull_back_sq hBtB hBBt (hJ2 5)
  rw [hX5_eq] at hX5_sq
  have huv : u * u + v * v = 1 := plane56_norm_of_sq hX5_sq
  let F : Fin 7 → M8 := fun r =>
    if r = 5 then u • Lr 5 + v • Lr 6
    else if r = 6 then (-v) • Lr 5 + u • Lr 6
    else Lr r
  have hF1 : ∀ r, (F r).transpose = -F r := by
    intro r
    fin_cases r <;> dsimp [F]
    · exact Lr_skew 0
    · exact Lr_skew 1
    · exact Lr_skew 2
    · exact Lr_skew 3
    · exact Lr_skew 4
    · exact plane56_skew u v
    · exact plane56_skew (-v) u
  have hF2 : ∀ r, F r * F r = -1 := by
    intro r
    fin_cases r <;> dsimp [F]
    · exact Lr_sq 0
    · exact Lr_sq 1
    · exact Lr_sq 2
    · exact Lr_sq 3
    · exact Lr_sq 4
    · exact plane56_sq huv
    · exact plane56_sq (by linarith)
  have h_lin_anti : ∀ (s : Fin 7) (p q : ℝ), s ≠ 5 → s ≠ 6 →
      Lr s * (p • Lr 5 + q • Lr 6) = -((p • Lr 5 + q • Lr 6) * Lr s) := by
    intro s p q hs5 hs6
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Lr_anti s 5 hs5, Lr_anti s 6 hs6, smul_neg, smul_neg, neg_add_rev]
    abel
  have h_56_anti : (u • Lr 5 + v • Lr 6) * ((-v) • Lr 5 + u • Lr 6) =
      -(((-v) • Lr 5 + u • Lr 6) * (u • Lr 5 + v • Lr 6)) := by
    have hp := plane56_anticomm u v (-v) u
    have h0 : -2 * (u * -v + v * u) = 0 := by ring
    rw [h0, zero_smul] at hp
    exact eq_neg_of_add_eq_zero_left hp
  have hF3 : ∀ r t : Fin 7, r ≠ t → F r * F t = -(F t * F r) := by
    intro r t hrt
    by_cases hr5 : r = 5
    · subst hr5
      by_cases ht6 : t = 6
      · subst ht6; dsimp [F]; exact h_56_anti
      · have ht5 : t ≠ 5 := hrt.symm
        have eF5 : F 5 = u • Lr 5 + v • Lr 6 := rfl
        have eFt : F t = Lr t := by dsimp [F]; rw [if_neg ht5, if_neg ht6]
        rw [eF5, eFt]
        have := h_lin_anti t u v ht5 ht6
        rw [this, neg_neg]
    · by_cases hr6 : r = 6
      · subst hr6
        by_cases ht5 : t = 5
        · subst ht5; dsimp [F]; rw [h_56_anti, neg_neg]
        · have ht6 : t ≠ 6 := hrt.symm
          have eF6 : F 6 = (-v) • Lr 5 + u • Lr 6 := rfl
          have eFt : F t = Lr t := by dsimp [F]; rw [if_neg ht5, if_neg ht6]
          rw [eF6, eFt]
          have := h_lin_anti t (-v) u ht5 ht6
          rw [this, neg_neg]
      · have eFr : F r = Lr r := by dsimp [F]; rw [if_neg hr5, if_neg hr6]
        by_cases ht5 : t = 5
        · subst ht5
          have eF5 : F 5 = u • Lr 5 + v • Lr 6 := rfl
          rw [eFr, eF5]
          exact h_lin_anti r u v hr5 hr6
        · by_cases ht6 : t = 6
          · subst ht6
            have eF6 : F 6 = (-v) • Lr 5 + u • Lr 6 := rfl
            rw [eFr, eF6]
            exact h_lin_anti r (-v) u hr5 hr6
          · have eFt : F t = Lr t := by dsimp [F]; rw [if_neg ht5, if_neg ht6]
            rw [eFr, eFt]
            exact Lr_anti r t hrt
  obtain ⟨hL1, hL2, hL3⟩ := conj_clifford hBtB hBBt hF1 hF2 hF3
  refine ⟨fun s => ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩, fun r => B * F r * B.transpose,
    emb_inj (by omega), ?_, hL1, hL2, hL3⟩
  intro s
  fin_cases s
  · exact conj_recover hBBt (hJB 0)
  · exact conj_recover hBBt (hJB 1)
  · exact conj_recover hBBt (hJB 2)
  · exact conj_recover hBBt (hJB 3)
  · exact conj_recover hBBt (hJB 4)
  · change B * F 5 * B.transpose = J 5
    have eF5 : F 5 = X5 := hX5_eq.symm
    rw [eF5]
    dsimp only [X5]
    calc B * (B.transpose * J 5 * B) * B.transpose
        = (B * B.transpose) * J 5 * (B * B.transpose) := by simp only [Matrix.mul_assoc]
      _ = J 5 := by rw [hBBt, Matrix.one_mul, Matrix.mul_one]

lemma no_eight (J : Fin 8 → M8)
    (hJ1 : ∀ s, (J s).transpose = -J s) (hJ2 : ∀ s, J s * J s = -1)
    (hJ3 : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) : False := by
  let J5 : Fin 5 → M8 := fun s => J ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩
  obtain ⟨B, hBtB, hBBt, hJB⟩ := conj_five_basis J5
    (fun s => hJ1 ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩)
    (fun s => hJ2 ⟨s.1, Nat.lt_of_lt_of_le s.2 (by omega)⟩)
    (fun s t h => hJ3 _ _ (sub_ne (by omega) h))
  let X5 : M8 := B.transpose * J 5 * B
  let X6 : M8 := B.transpose * J 6 * B
  let X7 : M8 := B.transpose * J 7 * B
  have e5 : X5 = (-X5 0 6) • Lr 5 + (X5 0 7) • Lr 6 :=
    anticomm_five
      (pull_back_Lr (s := 0) hBtB hBBt (hJB 0) (hJ3 5 0 (by decide)))
      (pull_back_Lr (s := 1) hBtB hBBt (hJB 1) (hJ3 5 1 (by decide)))
      (pull_back_Lr (s := 2) hBtB hBBt (hJB 2) (hJ3 5 2 (by decide)))
      (pull_back_Lr (s := 3) hBtB hBBt (hJB 3) (hJ3 5 3 (by decide)))
      (pull_back_Lr (s := 4) hBtB hBBt (hJB 4) (hJ3 5 4 (by decide)))
  have e6 : X6 = (-X6 0 6) • Lr 5 + (X6 0 7) • Lr 6 :=
    anticomm_five
      (pull_back_Lr (s := 0) hBtB hBBt (hJB 0) (hJ3 6 0 (by decide)))
      (pull_back_Lr (s := 1) hBtB hBBt (hJB 1) (hJ3 6 1 (by decide)))
      (pull_back_Lr (s := 2) hBtB hBBt (hJB 2) (hJ3 6 2 (by decide)))
      (pull_back_Lr (s := 3) hBtB hBBt (hJB 3) (hJ3 6 3 (by decide)))
      (pull_back_Lr (s := 4) hBtB hBBt (hJB 4) (hJ3 6 4 (by decide)))
  have e7 : X7 = (-X7 0 6) • Lr 5 + (X7 0 7) • Lr 6 :=
    anticomm_five
      (pull_back_Lr (s := 0) hBtB hBBt (hJB 0) (hJ3 7 0 (by decide)))
      (pull_back_Lr (s := 1) hBtB hBBt (hJB 1) (hJ3 7 1 (by decide)))
      (pull_back_Lr (s := 2) hBtB hBBt (hJB 2) (hJ3 7 2 (by decide)))
      (pull_back_Lr (s := 3) hBtB hBBt (hJB 3) (hJ3 7 3 (by decide)))
      (pull_back_Lr (s := 4) hBtB hBBt (hJB 4) (hJ3 7 4 (by decide)))
  let u5 : ℝ := -X5 0 6
  let v5 : ℝ := X5 0 7
  let u6 : ℝ := -X6 0 6
  let v6 : ℝ := X6 0 7
  let u7 : ℝ := -X7 0 6
  let v7 : ℝ := X7 0 7
  have q5 := pull_back_sq hBtB hBBt (hJ2 5); change X5 * X5 = -1 at q5; rw [e5] at q5
  have q6 := pull_back_sq hBtB hBBt (hJ2 6); change X6 * X6 = -1 at q6; rw [e6] at q6
  have q7 := pull_back_sq hBtB hBBt (hJ2 7); change X7 * X7 = -1 at q7; rw [e7] at q7
  have n5 : u5 * u5 + v5 * v5 = 1 := plane56_norm_of_sq q5
  have n6 : u6 * u6 + v6 * v6 = 1 := plane56_norm_of_sq q6
  have n7 : u7 * u7 + v7 * v7 = 1 := plane56_norm_of_sq q7
  have a56 := pull_back_anti (B := B) hBBt (hJ3 5 6 (by decide))
  change X5 * X6 = -(X6 * X5) at a56; rw [e5, e6] at a56
  have a57 := pull_back_anti (B := B) hBBt (hJ3 5 7 (by decide))
  change X5 * X7 = -(X7 * X5) at a57; rw [e5, e7] at a57
  have a67 := pull_back_anti (B := B) hBBt (hJ3 6 7 (by decide))
  change X6 * X7 = -(X7 * X6) at a67; rw [e6, e7] at a67
  have o56 : u5 * u6 + v5 * v6 = 0 := plane56_orth_of_anti a56
  have o57 : u5 * u7 + v5 * v7 = 0 := plane56_orth_of_anti a57
  have o67 : u6 * u7 + v6 * v7 = 0 := plane56_orth_of_anti a67
  let d : ℝ := u5 * v6 - v5 * u6
  have hd : d * d = 1 := by
    calc d * d = (u5 * u5 + v5 * v5) * (u6 * u6 + v6 * v6) -
          (u5 * u6 + v5 * v6) * (u5 * u6 + v5 * v6) := by dsimp [d]; ring
      _ = 1 * 1 - 0 * 0 := by rw [n5, n6, o56]
      _ = 1 := by norm_num
  have hu7 : u7 * d = 0 := by
    calc u7 * d = v6 * (u5 * u7 + v5 * v7) - v5 * (u6 * u7 + v6 * v7) := by dsimp [d]; ring
      _ = v6 * 0 - v5 * 0 := by rw [o57, o67]
      _ = 0 := by ring
  have hv7 : v7 * d = 0 := by
    calc v7 * d = u5 * (u6 * u7 + v6 * v7) - u6 * (u5 * u7 + v5 * v7) := by dsimp [d]; ring
      _ = u5 * 0 - u6 * 0 := by rw [o57, o67]
      _ = 0 := by ring
  have hcomb : (1 : ℝ) = 0 := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ = (u7 * u7 + v7 * v7) * (d * d) := by rw [n7, hd]
      _ = (u7 * d) * (u7 * d) + (v7 * d) * (v7 * d) := by ring
      _ = 0 * 0 + 0 * 0 := by rw [hu7, hv7]
      _ = 0 := by norm_num
  exact one_ne_zero hcomb

theorem main : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro m J hm hJ1 hJ2 hJ3 hq
  have hsplit : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m := by omega
  rcases hsplit with rfl | rfl | rfl | rfl | rfl | hm8
  · exact case_m3 J hJ1 hJ2 hJ3 (hq rfl)
  · exact case_m4 J hJ1 hJ2 hJ3
  · exact case_m5 J hJ1 hJ2 hJ3
  · exact case_m6 J hJ1 hJ2 hJ3
  · exact ⟨id, J, Function.injective_id, fun _ => rfl, hJ1, hJ2, hJ3⟩
  · exfalso
    exact no_eight (fun s => J ⟨s.1, Nat.lt_of_lt_of_le s.2 hm8⟩)
      (fun s => hJ1 ⟨s.1, Nat.lt_of_lt_of_le s.2 hm8⟩)
      (fun s => hJ2 ⟨s.1, Nat.lt_of_lt_of_le s.2 hm8⟩)
      (fun s t h => hJ3 _ _ (sub_ne hm8 h))

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1.main
