import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1
import Mathlib

/-
Dimension 4: an algebraic Osserman curvature tensor has a Clifford structure.

The trace of the Jacobi operators gives the Einstein condition, so the tensor is a scalar part plus
a self-dual part A and an anti-self-dual part B, two symmetric traceless 3 x 3 matrices. The trace
of the squared Jacobi operators then gives all 25 products of an entry of A and an entry of B equal
to zero, so A = 0 or B = 0. An orthogonal diagonalization of the other part gives three
anticommuting complex structures.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H2

open scoped BigOperators

/-- The tensor has a Clifford structure. -/
def IsClifford (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
  ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 4) (Fin 4) ℝ),
    (∀ s, (J s).transpose = -J s) ∧
    (∀ s, J s * J s = -1) ∧
    (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
    ∀ i j k l, R i j k l =
      a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))

/-- The Jacobi matrix. -/
def Jm (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

lemma det4 (A : Matrix (Fin 4) (Fin 4) ℝ) : A.det =
    A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
      A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
    A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
      A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
    A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
      A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
    A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
      A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have c0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have c1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have c2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have c3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have s00 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := rfl
  have s01 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have s02 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have s10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have s11 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have s12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have s20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have s21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have s22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have s30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have s31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have s32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := rfl
  have r0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have r1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have r2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, c0, c1, c2, c3, s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32, r0, r1, r2]
  ring

lemma trace_sq (M : Matrix (Fin 4) (Fin 4) ℝ) : (M * M).trace = M.trace ^ 2 -
    (M.charpoly.eval 1 + M.charpoly.eval (-1) - 2 * M.charpoly.eval 0) + 2 := by
  have e : ∀ t : ℝ, ∀ i j : Fin 4, (Matrix.scalar (Fin 4) t - M) i j =
      (if i = j then t else 0) - M i j := by
    intro t i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  simp only [Matrix.eval_charpoly, det4, e]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue,
    if_true, (by decide : ((0 : Fin 4) = 1) = False), (by decide : ((0 : Fin 4) = 2) = False), (by decide : ((0 : Fin 4) = 3) = False), (by decide : ((1 : Fin 4) = 0) = False), (by decide : ((1 : Fin 4) = 2) = False), (by decide : ((1 : Fin 4) = 3) = False), (by decide : ((2 : Fin 4) = 0) = False), (by decide : ((2 : Fin 4) = 1) = False), (by decide : ((2 : Fin 4) = 3) = False), (by decide : ((3 : Fin 4) = 0) = False), (by decide : ((3 : Fin 4) = 1) = False), (by decide : ((3 : Fin 4) = 2) = False), if_false]
  ring

lemma Jm_smul (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (r : ℝ) (u : Fin 4 → ℝ) :
    Jm R (fun i => r * u i) = (r * r) • Jm R u := by
  ext l i
  simp only [Jm, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma traces {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {P : Polynomial ℝ}
    (hP : ∀ u : Fin 4 → ℝ, ∑ i, u i * u i = 1 → (Jm R u).charpoly = P) :
    ∃ t1 t2 : ℝ, ∀ v : Fin 4 → ℝ, (Jm R v).trace = t1 * ∑ i, v i * v i ∧
      (Jm R v * Jm R v).trace = t2 * (∑ i, v i * v i) ^ 2 := by
  refine ⟨-P.coeff 3, (-P.coeff 3) ^ 2 - (P.eval 1 + P.eval (-1) - 2 * P.eval 0) + 2, fun v => ?_⟩
  have hN : 0 ≤ ∑ i, v i * v i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases hN.eq_or_lt with h0 | hpos
  · have hv : ∀ i, v i = 0 := fun i => mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).1 h0.symm i
        (Finset.mem_univ i))
    have hJ : Jm R v = 0 := by
      ext l i
      simp [Jm, hv]
    rw [hJ, ← h0]
    simp
  · set N := ∑ i, v i * v i with hNd
    set r := Real.sqrt N with hr
    have hrr : r * r = N := Real.mul_self_sqrt hpos.le
    have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hu : ∑ i, (r⁻¹ * v i) * (r⁻¹ * v i) = 1 := by
      have : ∀ i, (r⁻¹ * v i) * (r⁻¹ * v i) = (r * r)⁻¹ * (v i * v i) := fun i => by
        rw [mul_inv]; ring
      simp only [this, ← Finset.mul_sum]
      rw [hrr, ← hNd]
      exact inv_mul_cancel₀ hpos.ne'
    have hc := hP (fun i => r⁻¹ * v i) hu
    have hv : v = fun i => r * (r⁻¹ * v i) := by
      funext i
      field_simp
    have hJ : Jm R v = N • Jm R (fun i => r⁻¹ * v i) := by
      conv_lhs => rw [hv]
      rw [Jm_smul R r (fun i => r⁻¹ * v i), hrr]
    have ht : (Jm R (fun i => r⁻¹ * v i)).trace = -P.coeff 3 := by
      rw [Matrix.trace_eq_neg_charpoly_coeff, hc]
      simp
    have ht2 := trace_sq (Jm R (fun i => r⁻¹ * v i))
    rw [hc, ht] at ht2
    constructor
    · rw [hJ, Matrix.trace_smul, ht, smul_eq_mul, mul_comm]
    · rw [hJ, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, ht2]
      simp only [smul_eq_mul]
      ring

lemma pair_symm {D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (z1 : ∀ i j k l, D i j k l = -D j i k l) (z2 : ∀ i j k l, D i j k l = -D i j l k)
    (z3 : ∀ i j k l, D i j k l + D j k i l + D k i j l = 0) (i j k l : Fin 4) :
    D i j k l = D k l i j := by
  linarith [z3 i j k l, z3 j k l i, z3 k l i j, z3 l i j k, z1 i j k l, z2 i j k l, z1 i j l k, z2 i j l k, z1 i k j l, z2 i k j l, z1 i k l j, z2 i k l j, z1 i l j k, z2 i l j k, z1 i l k j, z2 i l k j, z1 j i k l, z2 j i k l, z1 j i l k, z2 j i l k, z1 j k i l, z2 j k i l, z1 j k l i, z2 j k l i, z1 j l i k, z2 j l i k, z1 j l k i, z2 j l k i, z1 k i j l, z2 k i j l, z1 k i l j, z2 k i l j, z1 k j i l, z2 k j i l, z1 k j l i, z2 k j l i, z1 k l i j, z2 k l i j, z1 k l j i, z2 k l j i, z1 l i j k, z2 l i j k, z1 l i k j, z2 l i k j, z1 l j i k, z2 l j i k, z1 l j k i, z2 l j k i, z1 l k i j, z2 l k i j, z1 l k j i, z2 l k j i]

/-- A tensor with the curvature symmetries is zero when its 21 basic entries are zero. -/
lemma ext_zero {D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (z1 : ∀ i j k l, D i j k l = -D j i k l) (z2 : ∀ i j k l, D i j k l = -D i j l k)
    (z3 : ∀ i j k l, D i j k l + D j k i l + D k i j l = 0)
    (h0101 : D 0 1 0 1 = 0) (h0102 : D 0 1 0 2 = 0) (h0103 : D 0 1 0 3 = 0) (h0112 : D 0 1 1 2 = 0) (h0113 : D 0 1 1 3 = 0) (h0123 : D 0 1 2 3 = 0) (h0202 : D 0 2 0 2 = 0) (h0203 : D 0 2 0 3 = 0) (h0212 : D 0 2 1 2 = 0) (h0213 : D 0 2 1 3 = 0) (h0223 : D 0 2 2 3 = 0) (h0303 : D 0 3 0 3 = 0) (h0312 : D 0 3 1 2 = 0) (h0313 : D 0 3 1 3 = 0) (h0323 : D 0 3 2 3 = 0) (h1212 : D 1 2 1 2 = 0) (h1213 : D 1 2 1 3 = 0) (h1223 : D 1 2 2 3 = 0) (h1313 : D 1 3 1 3 = 0) (h1323 : D 1 3 2 3 = 0) (h2323 : D 2 3 2 3 = 0)
    (i j k l : Fin 4) : D i j k l = 0 := by
  have hp := pair_symm z1 z2 z3
  have h0201 : D 0 2 0 1 = 0 := by rw [hp]; exact h0102
  have h0301 : D 0 3 0 1 = 0 := by rw [hp]; exact h0103
  have h0302 : D 0 3 0 2 = 0 := by rw [hp]; exact h0203
  have h1201 : D 1 2 0 1 = 0 := by rw [hp]; exact h0112
  have h1202 : D 1 2 0 2 = 0 := by rw [hp]; exact h0212
  have h1203 : D 1 2 0 3 = 0 := by rw [hp]; exact h0312
  have h1301 : D 1 3 0 1 = 0 := by rw [hp]; exact h0113
  have h1302 : D 1 3 0 2 = 0 := by rw [hp]; exact h0213
  have h1303 : D 1 3 0 3 = 0 := by rw [hp]; exact h0313
  have h1312 : D 1 3 1 2 = 0 := by rw [hp]; exact h1213
  have h2301 : D 2 3 0 1 = 0 := by rw [hp]; exact h0123
  have h2302 : D 2 3 0 2 = 0 := by rw [hp]; exact h0223
  have h2303 : D 2 3 0 3 = 0 := by rw [hp]; exact h0323
  have h2312 : D 2 3 1 2 = 0 := by rw [hp]; exact h1223
  have h2313 : D 2 3 1 3 = 0 := by rw [hp]; exact h1323
  have up : ∀ i j k l : Fin 4, i < j → k < l → D i j k l = 0 := by
    intro i j k l
    fin_cases i <;> fin_cases j <;> intro q1 <;>
      first
      | exact absurd q1 (by decide)
      | (fin_cases k <;> fin_cases l <;> intro q2 <;>
          first
          | exact absurd q2 (by decide)
          | assumption)
  have up2 : ∀ i j k l : Fin 4, i < j → D i j k l = 0 := by
    intro i j k l h
    rcases lt_trichotomy k l with q | q | q
    · exact up i j k l h q
    · subst q
      linarith [z2 i j k k]
    · rw [z2, up i j l k h q, neg_zero]
  rcases lt_trichotomy i j with q | q | q
  · exact up2 i j k l q
  · subst q
    linarith [z1 i i k l]
  · rw [z1, up2 j i k l q, neg_zero]

/-- The self-dual forms. -/
def I4 : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]]

/-- The anti-self-dual forms. -/
def K4 : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]]

/-- The curvature tensor of a matrix of forms. -/
def T3 (I : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (i j k l : Fin 4) : ℝ :=
  ∑ p, ∑ q, A p q * (I p i l * I q j k - I p j l * I q i k - 2 * (I p i j * I q k l))

/-- The symmetric traceless matrix with five given entries. -/
def Sy (a11 a22 a12 a13 a23 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a11, a12, a13; a12, a22, a23; a13, a23, -a11 - a22]

lemma Sy_symm (a11 a22 a12 a13 a23 : ℝ) :
    (Sy a11 a22 a12 a13 a23).transpose = Sy a11 a22 a12 a13 a23 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The curvature tensor with scalar part `al`, self-dual part `a`, anti-self-dual part `b`. -/
def F4 (al a11 a22 a12 a13 a23 b11 b22 b12 b13 b23 : ℝ) (i j k l : Fin 4) : ℝ :=
  al * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
    (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
  (T3 I4 (Sy a11 a22 a12 a13 a23) i j k l + T3 K4 (Sy b11 b22 b12 b13 b23) i j k l)

lemma I4_skew (p : Fin 3) : (I4 p).transpose = -I4 p := by
  ext i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [I4]

lemma K4_skew (p : Fin 3) : (K4 p).transpose = -K4 p := by
  ext i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [K4]

set_option maxHeartbeats 4000000 in
lemma I4_rel (p q : Fin 3) : I4 p * I4 q + I4 q * I4 p =
    (if p = q then (-2 : ℝ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    simp [I4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

set_option maxHeartbeats 4000000 in
lemma K4_rel (p q : Fin 3) : K4 p * K4 q + K4 q * K4 p =
    (if p = q then (-2 : ℝ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    simp [K4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma T3_skew1 {I : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ} (hI : ∀ p, (I p).transpose = -I p)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A) (i j k l : Fin 4) :
    T3 I A i j k l = -T3 I A j i k l ∧ T3 I A i j k l = -T3 I A i j l k ∧
      T3 I A i j k l + T3 I A j k i l + T3 I A k i j l = 0 := by
  have s : ∀ p a b, I p a b = -I p b a := fun p a b => by
    have := congrFun (congrFun (hI p) b) a
    simpa using this
  have t : ∀ p q, A p q = A q p := fun p q => by
    have := congrFun (congrFun hA q) p
    simpa using this
  simp only [T3, Fin.sum_univ_three]
  rw [t 1 0, t 2 0, t 2 1]
  simp only [s _ j i, s _ k i, s _ l i, s _ k j, s _ l k]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- One half of the curvature together with the scalar part has a Clifford structure. -/
lemma cliff {I : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ} (hI : ∀ p, (I p).transpose = -I p)
    (hrel : ∀ p q, I p * I q + I q * I p =
      (if p = q then (-2 : ℝ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A) (al : ℝ)
    {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ i j k l, R i j k l = al * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) + T3 I A i j k l) : IsClifford R := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  obtain ⟨V, d, hV, hAd⟩ : ∃ (V : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      V.transpose * V = 1 ∧ A = V * Matrix.diagonal d * V.transpose := by
    have hs : star (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) =
        (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ).transpose := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_⟩
    · rw [← hs]
      exact Unitary.coe_star_mul_self _
    · rw [← hs]
      have h := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      exact h
  have hVs : ∀ s t, ∑ p, V p s * V p t = if s = t then 1 else 0 := by
    intro s t
    have := congrFun (congrFun hV s) t
    rw [Matrix.one_apply, Matrix.mul_apply] at this
    exact this
  have hAe : ∀ p q, A p q = ∑ s, V p s * d s * V q s := by
    intro p q
    conv_lhs => rw [hAd]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  let J : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := fun s => ∑ p, V p s • I p
  have hJJ : ∀ s t, J s * J t + J t * J s =
      (if s = t then (-2 : ℝ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    intro s t
    have e1 : J s * J t = ∑ p, ∑ q, (V p s * V q t) • (I p * I q) := by
      simp only [J, Finset.sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]
    have e2 : J t * J s = ∑ p, ∑ q, (V p s * V q t) • (I q * I p) := by
      simp only [J, Finset.sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm]
    rw [e1, e2]
    simp only [← Finset.sum_add_distrib, ← smul_add, hrel, smul_smul, ← Finset.sum_smul]
    congr 1
    have : ∀ p, ∑ q, V p s * V q t * (if p = q then (-2 : ℝ) else 0) = -2 * (V p s * V p t) := by
      intro p
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    simp only [this, ← Finset.mul_sum, hVs]
    split_ifs <;> ring
  refine ⟨3, al, d, J, ?_, ?_, ?_, ?_⟩
  · intro s
    simp only [J, Matrix.transpose_sum, Matrix.transpose_smul, hI, smul_neg, Finset.sum_neg_distrib]
  · intro s
    have h := hJJ s s
    rw [if_pos rfl, ← two_smul ℝ (J s * J s)] at h
    have h2 : (2 : ℝ) • (J s * J s) = (2 : ℝ) • (-1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      rw [h, neg_smul, smul_neg]
    exact smul_right_injective _ (two_ne_zero' ℝ) h2
  · intro s t hst
    have h := hJJ s t
    rw [if_neg hst, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  · intro i j k l
    rw [hR]
    congr 1
    have hJe : ∀ s a b, J s a b = ∑ p, V p s * I p a b := by
      intro s a b
      simp only [J, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [T3, hAe, hJe, Fin.sum_univ_three]
    ring

set_option maxHeartbeats 1000000 in
/-- The Einstein condition gives the normal form. -/
lemma normal {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (z1 : ∀ i j k l, R i j k l = -R j i k l) (z2 : ∀ i j k l, R i j k l = -R i j l k)
    (z3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) {t1 : ℝ}
    (ht : ∀ v : Fin 4 → ℝ, (Jm R v).trace = t1 * ∑ i, v i * v i) :
    ∃ al a11 a22 a12 a13 a23 b11 b22 b12 b13 b23 : ℝ,
      R = F4 al a11 a22 a12 a13 a23 b11 b22 b12 b13 b23 := by
  have hp := pair_symm z1 z2 z3
  have z0 : ∀ i k l, R i i k l = 0 := fun i k l => by linarith [z1 i i k l]
  have z0' : ∀ i j k, R i j k k = 0 := fun i j k => by linarith [z2 i j k k]
  have hv : ∀ x y z w : ℝ, (Jm R ![x, y, z, w]).trace = t1 * (x * x + y * y + z * z + w * w) := by
    intro x y z w
    rw [ht]
    simp [Fin.sum_univ_four]
  simp only [Jm, Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_four] at hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, z0, z0'] at hv
  simp only [z1 1 0, z1 2 0, z1 3 0, z1 2 1, z1 3 1, z1 3 2, z2 _ _ 1 0, z2 _ _ 2 0, z2 _ _ 3 0,
    z2 _ _ 2 1, z2 _ _ 3 1, z2 _ _ 3 2] at hv
  have s1 := hp 0 2 0 1
  have s2 := hp 0 3 0 1
  have s3 := hp 0 3 0 2
  have s4 := hp 1 2 0 1
  have s5 := hp 1 3 0 1
  have s6 := hp 2 3 0 1
  have s7 := hp 1 2 0 2
  have s8 := hp 1 3 0 2
  have s9 := hp 2 3 0 2
  have s10 := hp 1 2 0 3
  have s11 := hp 1 3 0 3
  have s12 := hp 2 3 0 3
  have s13 := hp 1 3 1 2
  have s14 := hp 2 3 1 2
  have s15 := hp 2 3 1 3
  have bb := z3 0 1 2 3
  rw [z1 2 0] at bb
  have q0 := hv 1 0 0 0
  have q1 := hv 0 1 0 0
  have q2 := hv 0 0 1 0
  have q3 := hv 0 0 0 1
  have q01 := hv 1 1 0 0
  have q02 := hv 1 0 1 0
  have q03 := hv 1 0 0 1
  have q12 := hv 0 1 1 0
  have q13 := hv 0 1 0 1
  have q23 := hv 0 0 1 1
  ring_nf at q0 q1 q2 q3 q01 q02 q03 q12 q13 q23
  obtain ⟨al, hal⟩ : ∃ t, t = -(R 0 1 0 1 + R 0 2 0 2 + R 0 3 0 3) / 3 := ⟨_, rfl⟩
  obtain ⟨a11, ha11⟩ : ∃ t, t = ((R 0 2 0 2 + R 0 3 0 3 - 2 * R 0 1 0 1) / 9 - R 0 1 2 3 / 3) / 2 := ⟨_, rfl⟩
  obtain ⟨a22, ha22⟩ : ∃ t, t = ((R 0 1 0 1 + R 0 3 0 3 - 2 * R 0 2 0 2) / 9 + R 0 2 1 3 / 3) / 2 := ⟨_, rfl⟩
  obtain ⟨a12, ha12⟩ : ∃ t, t = (-R 0 1 0 2 - R 0 2 2 3) / 6 := ⟨_, rfl⟩
  obtain ⟨a13, ha13⟩ : ∃ t, t = (-R 0 1 0 3 - R 0 1 1 2) / 6 := ⟨_, rfl⟩
  obtain ⟨a23, ha23⟩ : ∃ t, t = (-R 0 2 0 3 - R 0 2 1 2) / 6 := ⟨_, rfl⟩
  obtain ⟨b11, hb11⟩ : ∃ t, t = ((R 0 2 0 2 + R 0 3 0 3 - 2 * R 0 1 0 1) / 9 + R 0 1 2 3 / 3) / 2 := ⟨_, rfl⟩
  obtain ⟨b22, hb22⟩ : ∃ t, t = ((R 0 1 0 1 + R 0 3 0 3 - 2 * R 0 2 0 2) / 9 - R 0 2 1 3 / 3) / 2 := ⟨_, rfl⟩
  obtain ⟨b12, hb12⟩ : ∃ t, t = (-R 0 1 0 2 + R 0 2 2 3) / 6 := ⟨_, rfl⟩
  obtain ⟨b13, hb13⟩ : ∃ t, t = (-R 0 1 0 3 + R 0 1 1 2) / 6 := ⟨_, rfl⟩
  obtain ⟨b23, hb23⟩ : ∃ t, t = (-R 0 2 0 3 + R 0 2 1 2) / 6 := ⟨_, rfl⟩
  refine ⟨al, a11, a22, a12, a13, a23, b11, b22, b12, b13, b23, ?_⟩
  funext i j k l
  refine sub_eq_zero.1 (ext_zero (D := fun i j k l => R i j k l -
      F4 al a11 a22 a12 a13 a23 b11 b22 b12 b13 b23 i j k l)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j k l)
  · intro i j k l
    have h1 := fun a b c d e => (T3_skew1 I4_skew (Sy_symm a b c d e) i j k l).1
    have h2 := fun a b c d e => (T3_skew1 K4_skew (Sy_symm a b c d e) i j k l).1
    simp only [F4]
    rw [z1 i j k l, h1, h2]
    ring
  · intro i j k l
    have h1 := fun a b c d e => (T3_skew1 I4_skew (Sy_symm a b c d e) i j k l).2.1
    have h2 := fun a b c d e => (T3_skew1 K4_skew (Sy_symm a b c d e) i j k l).2.1
    simp only [F4]
    rw [z2 i j k l, h1, h2]
    ring
  · intro i j k l
    have h1 := fun a b c d e => (T3_skew1 I4_skew (Sy_symm a b c d e) i j k l).2.2
    have h2 := fun a b c d e => (T3_skew1 K4_skew (Sy_symm a b c d e) i j k l).2.2
    simp only [F4, eq_comm (a := k) (b := i), eq_comm (a := k) (b := j), eq_comm (a := j) (b := i)]
    linear_combination z3 i j k l - h1 _ _ _ _ _ - h2 _ _ _ _ _
  all_goals
    simp [F4, T3, Sy, I4, K4, Fin.sum_univ_three]
    linarith

set_option maxHeartbeats 2000000 in
/-- The part of `W` with one entry of the self-dual matrix. -/
def W1 (b11 b22 b12 b13 b23 x y z w : ℝ) : ℝ :=
  b11 * (2*(w^4 - 6*w^2*y^2 + x^4 - 6*x^2*z^2 + y^4 + z^4)) +
  b22 * (w^4 + 6*w^2*x^2 - 6*w^2*y^2 - 6*w^2*z^2 - 24*w*x*y*z + x^4 - 6*x^2*y^2 - 6*x^2*z^2 + y^4 + 6*y^2*z^2 + z^4) +
  b12 * (-4*(-w^3*x + 3*w^2*y*z + w*x^3 + 3*w*x*y^2 - 3*w*x*z^2 - 3*x^2*y*z - y^3*z + y*z^3)) +
  b13 * (8*(-w^3*y + w*y^3 + x^3*z - x*z^3)) +
  b23 * (-4*(w^3*z + 3*w^2*x*y + 3*w*x^2*z - 3*w*y^2*z - w*z^3 + x^3*y - x*y^3 - 3*x*y*z^2))

set_option maxHeartbeats 2000000 in
/-- The part of `W` with one entry of the self-dual matrix. -/
def W2 (b11 b22 b12 b13 b23 x y z w : ℝ) : ℝ :=
  b11 * (w^4 + 6*w^2*x^2 - 6*w^2*y^2 - 6*w^2*z^2 + 24*w*x*y*z + x^4 - 6*x^2*y^2 - 6*x^2*z^2 + y^4 + 6*y^2*z^2 + z^4) +
  b22 * (2*(w^4 - 6*w^2*z^2 + x^4 - 6*x^2*y^2 + y^4 + z^4)) +
  b12 * (4*(-w^3*x - 3*w^2*y*z + w*x^3 - 3*w*x*y^2 + 3*w*x*z^2 + 3*x^2*y*z - y^3*z + y*z^3)) +
  b13 * (4*(-w^3*y + 3*w^2*x*z - 3*w*x^2*y + w*y^3 + 3*w*y*z^2 + x^3*z - 3*x*y^2*z - x*z^3)) +
  b23 * (-8*(w^3*z - w*z^3 + x^3*y - x*y^3))

set_option maxHeartbeats 2000000 in
/-- The part of `W` with one entry of the self-dual matrix. -/
def W3 (b11 b22 b12 b13 b23 x y z w : ℝ) : ℝ :=
  b11 * (4*(-w^3*x - 3*w^2*y*z + w*x^3 + 3*w*x*y^2 - 3*w*x*z^2 + 3*x^2*y*z + y^3*z - y*z^3)) +
  b22 * (-4*(-w^3*x + 3*w^2*y*z + w*x^3 - 3*w*x*y^2 + 3*w*x*z^2 - 3*x^2*y*z + y^3*z - y*z^3)) +
  b12 * (2*(w^4 - 6*w^2*x^2 + x^4 - y^4 + 6*y^2*z^2 - z^4)) +
  b13 * (-4*(w^3*z - 3*w^2*x*y - 3*w*x^2*z - 3*w*y^2*z + w*z^3 + x^3*y + x*y^3 - 3*x*y*z^2)) +
  b23 * (4*(-w^3*y - 3*w^2*x*z + 3*w*x^2*y - w*y^3 + 3*w*y*z^2 + x^3*z - 3*x*y^2*z + x*z^3))

set_option maxHeartbeats 2000000 in
/-- The part of `W` with one entry of the self-dual matrix. -/
def W4 (b11 b22 b12 b13 b23 x y z w : ℝ) : ℝ :=
  b11 * (-8*(w^3*y - w*y^3 + x^3*z - x*z^3)) +
  b22 * (-4*(w^3*y + 3*w^2*x*z + 3*w*x^2*y - w*y^3 - 3*w*y*z^2 + x^3*z - 3*x*y^2*z - x*z^3)) +
  b12 * (4*(-w^3*z - 3*w^2*x*y + 3*w*x^2*z + 3*w*y^2*z - w*z^3 + x^3*y + x*y^3 - 3*x*y*z^2)) +
  b13 * (2*(-w^4 + 6*w^2*y^2 + x^4 - 6*x^2*z^2 - y^4 + z^4)) +
  b23 * (-4*(w^3*x - 3*w^2*y*z + w*x^3 - 3*w*x*y^2 - 3*w*x*z^2 - 3*x^2*y*z + y^3*z + y*z^3))

set_option maxHeartbeats 2000000 in
/-- The part of `W` with one entry of the self-dual matrix. -/
def W5 (b11 b22 b12 b13 b23 x y z w : ℝ) : ℝ :=
  b11 * (4*(-w^3*z + 3*w^2*x*y - 3*w*x^2*z + 3*w*y^2*z + w*z^3 + x^3*y - x*y^3 - 3*x*y*z^2)) +
  b22 * (8*(-w^3*z + w*z^3 + x^3*y - x*y^3)) +
  b12 * (-4*(w^3*y - 3*w^2*x*z - 3*w*x^2*y + w*y^3 - 3*w*y*z^2 + x^3*z - 3*x*y^2*z + x*z^3)) +
  b13 * (4*(w^3*x + 3*w^2*y*z + w*x^3 - 3*w*x*y^2 - 3*w*x*z^2 + 3*x^2*y*z - y^3*z - y*z^3)) +
  b23 * (2*(-w^4 + 6*w^2*z^2 + x^4 - 6*x^2*y^2 + y^4 - z^4))

/-- The mixed part of the trace of the squared Jacobi matrix. -/
def W (a11 a22 a12 a13 a23 b11 b22 b12 b13 b23 x y z w : ℝ) : ℝ :=
  a11 * W1 b11 b22 b12 b13 b23 x y z w +
  a22 * W2 b11 b22 b12 b13 b23 x y z w +
  a12 * W3 b11 b22 b12 b13 b23 x y z w +
  a13 * W4 b11 b22 b12 b13 b23 x y z w +
  a23 * W5 b11 b22 b12 b13 b23 x y z w

set_option maxHeartbeats 4000000 in
/-- The Jacobi matrix of the normal form. -/
lemma Jm_F4 (al a11 a22 a12 a13 a23 b11 b22 b12 b13 b23 x y z w : ℝ) :
    Jm (F4 al a11 a22 a12 a13 a23 b11 b22 b12 b13 b23) ![x, y, z, w] =
    !![-3*a11*w^2 + 3*a11*y^2 + 6*a12*y*z + 6*a13*w*y - 3*a22*w^2 + 3*a22*z^2 + 6*a23*w*z + al*w^2 + al*y^2 + al*z^2 - 3*b11*w^2 + 3*b11*y^2 + 6*b12*y*z + 6*b13*w*y - 3*b22*w^2 + 3*b22*z^2 + 6*b23*w*z, -3*a11*w*z - 3*a11*x*y - 3*a12*w*y - 3*a12*x*z - 3*a13*w*x + 3*a13*y*z - 6*a22*w*z - 3*a23*w^2 + 3*a23*z^2 - al*x*y + 3*b11*w*z - 3*b11*x*y + 3*b12*w*y - 3*b12*x*z - 3*b13*w*x - 3*b13*y*z + 6*b22*w*z + 3*b23*w^2 - 3*b23*z^2, 6*a11*w*y + 3*a12*w*z - 3*a12*x*y + 3*a13*w^2 - 3*a13*y^2 + 3*a22*w*y - 3*a22*x*z - 3*a23*w*x - 3*a23*y*z - al*x*z - 6*b11*w*y - 3*b12*w*z - 3*b12*x*y - 3*b13*w^2 + 3*b13*y^2 - 3*b22*w*y - 3*b22*x*z - 3*b23*w*x + 3*b23*y*z, 3*a11*w*x - 3*a11*y*z + 3*a12*y^2 - 3*a12*z^2 - 3*a13*w*z - 3*a13*x*y + 3*a22*w*x + 3*a22*y*z + 3*a23*w*y - 3*a23*x*z - al*w*x + 3*b11*w*x + 3*b11*y*z - 3*b12*y^2 + 3*b12*z^2 + 3*b13*w*z - 3*b13*x*y + 3*b22*w*x - 3*b22*y*z - 3*b23*w*y - 3*b23*x*z;
    -3*a11*w*z - 3*a11*x*y - 3*a12*w*y - 3*a12*x*z - 3*a13*w*x + 3*a13*y*z - 6*a22*w*z - 3*a23*w^2 + 3*a23*z^2 - al*x*y + 3*b11*w*z - 3*b11*x*y + 3*b12*w*y - 3*b12*x*z - 3*b13*w*x - 3*b13*y*z + 6*b22*w*z + 3*b23*w^2 - 3*b23*z^2, 3*a11*x^2 - 3*a11*z^2 + 6*a12*w*x - 6*a13*x*z + 3*a22*w^2 - 3*a22*z^2 - 6*a23*w*z + al*w^2 + al*x^2 + al*z^2 + 3*b11*x^2 - 3*b11*z^2 - 6*b12*w*x + 6*b13*x*z + 3*b22*w^2 - 3*b22*z^2 - 6*b23*w*z, -3*a11*w*x + 3*a11*y*z - 3*a12*w^2 + 3*a12*x^2 + 3*a13*w*z + 3*a13*x*y + 3*a22*w*x + 3*a22*y*z + 3*a23*w*y - 3*a23*x*z - al*y*z + 3*b11*w*x + 3*b11*y*z - 3*b12*w^2 + 3*b12*x^2 + 3*b13*w*z - 3*b13*x*y - 3*b22*w*x + 3*b22*y*z + 3*b23*w*y + 3*b23*x*z, 6*a11*x*z + 3*a12*w*z - 3*a12*x*y + 3*a13*x^2 - 3*a13*z^2 - 3*a22*w*y + 3*a22*x*z + 3*a23*w*x + 3*a23*y*z - al*w*y - 6*b11*x*z + 3*b12*w*z + 3*b12*x*y + 3*b13*x^2 - 3*b13*z^2 - 3*b22*w*y - 3*b22*x*z - 3*b23*w*x + 3*b23*y*z;
    6*a11*w*y + 3*a12*w*z - 3*a12*x*y + 3*a13*w^2 - 3*a13*y^2 + 3*a22*w*y - 3*a22*x*z - 3*a23*w*x - 3*a23*y*z - al*x*z - 6*b11*w*y - 3*b12*w*z - 3*b12*x*y - 3*b13*w^2 + 3*b13*y^2 - 3*b22*w*y - 3*b22*x*z - 3*b23*w*x + 3*b23*y*z, -3*a11*w*x + 3*a11*y*z - 3*a12*w^2 + 3*a12*x^2 + 3*a13*w*z + 3*a13*x*y + 3*a22*w*x + 3*a22*y*z + 3*a23*w*y - 3*a23*x*z - al*y*z + 3*b11*w*x + 3*b11*y*z - 3*b12*w^2 + 3*b12*x^2 + 3*b13*w*z - 3*b13*x*y - 3*b22*w*x + 3*b22*y*z + 3*b23*w*y + 3*b23*x*z, 3*a11*w^2 - 3*a11*y^2 - 6*a12*w*x - 6*a13*w*y + 3*a22*x^2 - 3*a22*y^2 + 6*a23*x*y + al*w^2 + al*x^2 + al*y^2 + 3*b11*w^2 - 3*b11*y^2 + 6*b12*w*x - 6*b13*w*y + 3*b22*x^2 - 3*b22*y^2 - 6*b23*x*y, -3*a11*w*z - 3*a11*x*y + 3*a12*w*y + 3*a12*x*z - 3*a13*w*x + 3*a13*y*z - 6*a22*x*y + 3*a23*x^2 - 3*a23*y^2 - al*w*z - 3*b11*w*z + 3*b11*x*y + 3*b12*w*y - 3*b12*x*z + 3*b13*w*x + 3*b13*y*z + 6*b22*x*y + 3*b23*x^2 - 3*b23*y^2;
    3*a11*w*x - 3*a11*y*z + 3*a12*y^2 - 3*a12*z^2 - 3*a13*w*z - 3*a13*x*y + 3*a22*w*x + 3*a22*y*z + 3*a23*w*y - 3*a23*x*z - al*w*x + 3*b11*w*x + 3*b11*y*z - 3*b12*y^2 + 3*b12*z^2 + 3*b13*w*z - 3*b13*x*y + 3*b22*w*x - 3*b22*y*z - 3*b23*w*y - 3*b23*x*z, 6*a11*x*z + 3*a12*w*z - 3*a12*x*y + 3*a13*x^2 - 3*a13*z^2 - 3*a22*w*y + 3*a22*x*z + 3*a23*w*x + 3*a23*y*z - al*w*y - 6*b11*x*z + 3*b12*w*z + 3*b12*x*y + 3*b13*x^2 - 3*b13*z^2 - 3*b22*w*y - 3*b22*x*z - 3*b23*w*x + 3*b23*y*z, -3*a11*w*z - 3*a11*x*y + 3*a12*w*y + 3*a12*x*z - 3*a13*w*x + 3*a13*y*z - 6*a22*x*y + 3*a23*x^2 - 3*a23*y^2 - al*w*z - 3*b11*w*z + 3*b11*x*y + 3*b12*w*y - 3*b12*x*z + 3*b13*w*x + 3*b13*y*z + 6*b22*x*y + 3*b23*x^2 - 3*b23*y^2, -3*a11*x^2 + 3*a11*z^2 - 6*a12*y*z + 6*a13*x*z - 3*a22*x^2 + 3*a22*y^2 - 6*a23*x*y + al*x^2 + al*y^2 + al*z^2 - 3*b11*x^2 + 3*b11*z^2 - 6*b12*y*z - 6*b13*x*z - 3*b22*x^2 + 3*b22*y^2 + 6*b23*x*y] := by
  ext l i
  fin_cases l <;> fin_cases i <;>
    (simp [Jm, F4, T3, Sy, I4, K4, Fin.sum_univ_three, Fin.sum_univ_four]; ring)

set_option maxHeartbeats 4000000 in
lemma quad (al a11 a22 a12 a13 a23 b11 b22 b12 b13 b23 t2 : ℝ)
    (ht : ∀ v : Fin 4 → ℝ, (Jm (F4 al a11 a22 a12 a13 a23 b11 b22 b12 b13 b23) v *
      Jm (F4 al a11 a22 a12 a13 a23 b11 b22 b12 b13 b23) v).trace = t2 * (∑ i, v i * v i) ^ 2) :
    ∃ κ : ℝ, ∀ x y z w : ℝ,
      W a11 a22 a12 a13 a23 b11 b22 b12 b13 b23 x y z w =
      κ * (x * x + y * y + z * z + w * w) ^ 2 := by
  refine ⟨(t2 - (3 * al ^ 2 + 9 * (a11 ^ 2 + a22 ^ 2 + (a11 + a22) ^ 2 +
    2 * (a12 ^ 2 + a13 ^ 2 + a23 ^ 2) + (b11 ^ 2 + b22 ^ 2 + (b11 + b22) ^ 2 +
    2 * (b12 ^ 2 + b13 ^ 2 + b23 ^ 2))))) / 18, fun x y z w => ?_⟩
  have h := ht ![x, y, z, w]
  rw [Jm_F4] at h
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  simp only [W, W1, W2, W3, W4, W5]
  linear_combination h / 18

set_option maxHeartbeats 4000000 in
lemma split {a11 a22 a12 a13 a23 b11 b22 b12 b13 b23 κ : ℝ} (h : ∀ x y z w : ℝ,
      W a11 a22 a12 a13 a23 b11 b22 b12 b13 b23 x y z w =
      κ * (x * x + y * y + z * z + w * w) ^ 2) :
    (a11 = 0 ∧ a22 = 0 ∧ a12 = 0 ∧ a13 = 0 ∧ a23 = 0) ∨
    (b11 = 0 ∧ b22 = 0 ∧ b12 = 0 ∧ b13 = 0 ∧ b23 = 0) := by
  have e0 : 2*a11*b11 + a11*b22 + 2*a12*b12 - 2*a13*b13 + a22*b11 + 2*a22*b22 - 2*a23*b23 = 1 * κ := by
    have q := h (0) (0) (0) (1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e1 : 2*a11*b11 + a11*b22 - 2*a12*b12 + 2*a13*b13 + a22*b11 + 2*a22*b22 - 2*a23*b23 = 1 * κ := by
    have q := h (0) (0) (1) (0)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e2 : 2*a11*b11 + a11*b22 - 2*a12*b12 - 2*a13*b13 + a22*b11 + 2*a22*b22 + 2*a23*b23 = 1 * κ := by
    have q := h (0) (1) (0) (0)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e3 : 2*a11*b11 + a11*b22 + 2*a12*b12 + 2*a13*b13 + a22*b11 + 2*a22*b22 + 2*a23*b23 = 1 * κ := by
    have q := h (1) (0) (0) (0)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e4 : 4*a11*b11 - 4*a11*b22 - 8*a12*b13 - 8*a13*b12 - 4*a22*b11 - 8*a22*b22 + 8*a23*b23 = 4 * κ := by
    have q := h (0) (0) (1) (1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e5 : 4*a11*b11 - 4*a11*b22 + 8*a12*b13 + 8*a13*b12 - 4*a22*b11 - 8*a22*b22 + 8*a23*b23 = 4 * κ := by
    have q := h (0) (0) (1) (-1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e6 : -8*a11*b11 - 4*a11*b22 - 8*a12*b23 + 8*a13*b13 - 4*a22*b11 + 4*a22*b22 - 8*a23*b12 = 4 * κ := by
    have q := h (0) (1) (0) (1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e7 : -8*a11*b11 - 4*a11*b22 + 8*a12*b23 + 8*a13*b13 - 4*a22*b11 + 4*a22*b22 + 8*a23*b12 = 4 * κ := by
    have q := h (0) (1) (0) (-1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e8 : 4*a11*b11 + 8*a11*b22 + 8*a12*b12 - 8*a13*b23 + 8*a22*b11 + 4*a22*b22 - 8*a23*b13 = 4 * κ := by
    have q := h (0) (1) (1) (0)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e9 : 4*a11*b11 + 8*a11*b22 + 8*a12*b12 + 8*a13*b23 + 8*a22*b11 + 4*a22*b22 + 8*a23*b13 = 4 * κ := by
    have q := h (0) (1) (-1) (0)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e10 : 4*a11*b11 + 8*a11*b22 - 8*a12*b12 - 8*a13*b23 + 8*a22*b11 + 4*a22*b22 + 8*a23*b13 = 4 * κ := by
    have q := h (1) (0) (0) (1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e11 : -8*a11*b11 - 4*a11*b22 + 8*a12*b23 - 8*a13*b13 - 4*a22*b11 + 4*a22*b22 - 8*a23*b12 = 4 * κ := by
    have q := h (1) (0) (1) (0)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e12 : 4*a11*b11 - 4*a11*b22 - 8*a12*b13 + 8*a13*b12 - 4*a22*b11 - 8*a22*b22 - 8*a23*b23 = 4 * κ := by
    have q := h (1) (1) (0) (0)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e13 : 34*a11*b11 - 7*a11*b22 - 24*a11*b23 + 30*a12*b12 - 40*a12*b13 - 40*a13*b12 - 30*a13*b13 - 7*a22*b11 - 14*a22*b22 - 48*a22*b23 - 24*a23*b11 - 48*a23*b22 + 14*a23*b23 = 25 * κ := by
    have q := h (0) (0) (1) (2)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e14 : -14*a11*b11 - 48*a11*b13 - 7*a11*b22 + 30*a12*b12 - 40*a12*b23 - 48*a13*b11 + 14*a13*b13 - 24*a13*b22 - 7*a22*b11 - 24*a22*b13 + 34*a22*b22 - 40*a23*b12 - 30*a23*b23 = 25 * κ := by
    have q := h (0) (1) (0) (2)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e15 : -6*a11*b11 - 12*a11*b12 - 3*a11*b22 + 12*a11*b23 - 12*a12*b11 + 10*a12*b12 + 4*a12*b13 - 12*a12*b22 + 4*a12*b23 + 4*a13*b12 + 10*a13*b13 + 12*a13*b22 + 4*a13*b23 - 3*a22*b11 - 12*a22*b12 + 12*a22*b13 - 6*a22*b22 + 12*a23*b11 + 4*a23*b12 + 4*a23*b13 + 10*a23*b23 = 9 * κ := by
    have q := h (0) (1) (1) (1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e16 : -6*a11*b11 - 12*a11*b12 - 3*a11*b22 - 12*a11*b23 - 12*a12*b11 + 10*a12*b12 - 4*a12*b13 - 12*a12*b22 - 4*a12*b23 - 4*a13*b12 + 10*a13*b13 - 12*a13*b22 + 4*a13*b23 - 3*a22*b11 - 12*a22*b12 - 12*a22*b13 - 6*a22*b22 - 12*a23*b11 - 4*a23*b12 + 4*a23*b13 + 10*a23*b23 = 9 * κ := by
    have q := h (0) (1) (1) (-1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e17 : -6*a11*b11 + 12*a11*b12 - 3*a11*b22 - 12*a11*b23 + 12*a12*b11 + 10*a12*b12 - 4*a12*b13 + 12*a12*b22 + 4*a12*b23 - 4*a13*b12 + 10*a13*b13 + 12*a13*b22 - 4*a13*b23 - 3*a22*b11 + 12*a22*b12 + 12*a22*b13 - 6*a22*b22 - 12*a23*b11 + 4*a23*b12 - 4*a23*b13 + 10*a23*b23 = 9 * κ := by
    have q := h (0) (1) (-1) (1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e18 : 34*a11*b11 - 24*a11*b12 + 41*a11*b22 - 24*a12*b11 + 14*a12*b12 + 24*a12*b22 + 30*a13*b13 - 40*a13*b23 + 41*a22*b11 + 24*a22*b12 + 34*a22*b22 - 40*a23*b13 - 30*a23*b23 = 25 * κ := by
    have q := h (0) (1) (2) (0)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e19 : 34*a11*b11 + 24*a11*b12 + 41*a11*b22 - 24*a12*b11 - 14*a12*b12 + 24*a12*b22 - 30*a13*b13 - 40*a13*b23 + 41*a22*b11 - 24*a22*b12 + 34*a22*b22 + 40*a23*b13 - 30*a23*b23 = 25 * κ := by
    have q := h (1) (0) (0) (2)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e20 : -6*a11*b11 + 12*a11*b12 - 3*a11*b22 - 12*a11*b23 - 12*a12*b11 - 10*a12*b12 + 4*a12*b13 - 12*a12*b22 - 4*a12*b23 + 4*a13*b12 - 10*a13*b13 - 12*a13*b22 + 4*a13*b23 - 3*a22*b11 + 12*a22*b12 + 12*a22*b13 - 6*a22*b22 - 12*a23*b11 + 4*a23*b12 - 4*a23*b13 + 10*a23*b23 = 9 * κ := by
    have q := h (1) (0) (1) (1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e21 : -6*a11*b11 - 12*a11*b12 - 3*a11*b22 + 12*a11*b23 + 12*a12*b11 - 10*a12*b12 - 4*a12*b13 + 12*a12*b22 - 4*a12*b23 - 4*a13*b12 - 10*a13*b13 - 12*a13*b22 - 4*a13*b23 - 3*a22*b11 - 12*a22*b12 + 12*a22*b13 - 6*a22*b22 + 12*a23*b11 + 4*a23*b12 + 4*a23*b13 + 10*a23*b23 = 9 * κ := by
    have q := h (1) (0) (1) (-1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e22 : -14*a11*b11 - 48*a11*b13 - 7*a11*b22 - 30*a12*b12 + 40*a12*b23 + 48*a13*b11 - 14*a13*b13 + 24*a13*b22 - 7*a22*b11 - 24*a22*b13 + 34*a22*b22 - 40*a23*b12 - 30*a23*b23 = 25 * κ := by
    have q := h (1) (0) (2) (0)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e23 : -6*a11*b11 - 12*a11*b12 - 3*a11*b22 - 12*a11*b23 + 12*a12*b11 - 10*a12*b12 + 4*a12*b13 + 12*a12*b22 + 4*a12*b23 - 4*a13*b12 + 10*a13*b13 - 12*a13*b22 + 4*a13*b23 - 3*a22*b11 - 12*a22*b12 - 12*a22*b13 - 6*a22*b22 + 12*a23*b11 + 4*a23*b12 - 4*a23*b13 - 10*a23*b23 = 9 * κ := by
    have q := h (1) (1) (0) (1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e24 : 34*a11*b11 - 7*a11*b22 + 24*a11*b23 - 30*a12*b12 - 40*a12*b13 + 40*a13*b12 - 30*a13*b13 - 7*a22*b11 - 14*a22*b22 + 48*a22*b23 - 24*a23*b11 - 48*a23*b22 - 14*a23*b23 = 25 * κ := by
    have q := h (1) (2) (0) (0)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have e25 : -16*a11*b11 - 32*a11*b22 + 32*a12*b13 + 32*a13*b23 + 16*a22*b11 - 16*a22*b22 + 32*a23*b12 = 16 * κ := by
    have q := h (1) (1) (1) (1)
    simp only [W, W1, W2, W3, W4, W5] at q
    linear_combination q
  have p_a11_b11 : a11 * b11 = 0 := by
    linear_combination (1/9)*e0 + (1/9)*e1 + (-1/18)*e2 + (1/6)*e3 + (1/72)*e4 + (1/72)*e5 + (-1/36)*e6 + (-1/36)*e7 + (-1/36)*e8 + (-1/36)*e9
  have p_a11_b22 : a11 * b22 = 0 := by
    linear_combination (-1/18)*e0 + (1/9)*e1 + (1/9)*e2 + (-1/2)*e3 + (1/72)*e4 + (1/18)*e5 + (1/72)*e6 + (1/18)*e7 + (1/18)*e8 + (7/72)*e9 + (-1/24)*e10 + (-1/24)*e11 + (-1/24)*e12 + (-1/48)*e25
  have p_a11_b12 : a11 * b12 = 0 := by
    linear_combination (-1/6)*e0 + (1/12)*e1 + (-7/96)*e2 + (1/32)*e3 + (1/32)*e4 + (1/96)*e5 + (1/48)*e6 + (1/48)*e7 + (1/16)*e8 + (1/48)*e9 + (-1/24)*e10 + (-1/96)*e15 + (-1/48)*e16 + (-1/96)*e17 + (-1/96)*e18 + (1/96)*e19 + (1/96)*e20 + (-1/96)*e21
  have p_a11_b13 : a11 * b13 = 0 := by
    linear_combination (1/12)*e0 + (1/12)*e1 + (1/32)*e2 + (-13/96)*e3 + (1/48)*e4 + (1/48)*e5 + (1/16)*e6 + (1/48)*e7 + (1/48)*e8 + (1/48)*e9 + (1/24)*e11 + (-1/96)*e14 + (-1/96)*e15 + (-1/96)*e17 + (-1/96)*e20 + (-1/96)*e21 + (-1/96)*e22
  have p_a11_b23 : a11 * b23 = 0 := by
    linear_combination (-1/8)*e0 + (1/4)*e1 + (-1/24)*e2 + (-1/3)*e3 + (1/24)*e4 + (1/16)*e5 + (1/48)*e6 + (1/16)*e7 + (1/16)*e8 + (1/16)*e9 + (-1/24)*e10 + (-1/48)*e12 + (-1/48)*e15 + (-1/48)*e17 + (-1/48)*e20 + (1/48)*e21 + (-1/24)*e23
  have p_a22_b11 : a22 * b11 = 0 := by
    linear_combination (-2/9)*e0 + (-1/18)*e1 + (-1/18)*e2 + (1/3)*e3 + (-1/36)*e4 + (-5/72)*e5 + (-1/36)*e6 + (-5/72)*e7 + (1/72)*e8 + (-1/36)*e9 + (1/24)*e10 + (1/24)*e11 + (1/24)*e12 + (1/48)*e25
  have p_a22_b22 : a22 * b22 = 0 := by
    linear_combination (1/9)*e0 + (-1/18)*e1 + (1/9)*e2 + (1/6)*e3 + (-1/36)*e4 + (-1/36)*e5 + (1/72)*e6 + (1/72)*e7 + (-1/36)*e8 + (-1/36)*e9
  have p_a22_b12 : a22 * b12 = 0 := by
    linear_combination (1/8)*e0 + (-5/24)*e1 + (-5/96)*e2 + (1/96)*e3 + (1/32)*e4 + (1/96)*e5 + (1/48)*e6 + (1/48)*e7 + (-1/24)*e8 + (1/48)*e9 + (1/16)*e10 + (-1/96)*e15 + (-1/48)*e16 + (-1/96)*e17 + (1/96)*e18 + (-1/96)*e19 + (1/96)*e20 + (-1/96)*e21
  have p_a22_b13 : a22 * b13 = 0 := by
    linear_combination (1/24)*e0 + (1/8)*e1 + (-1/6)*e2 + (1/4)*e3 + (-1/24)*e4 + (-1/24)*e5 + (-1/24)*e6 + (-1/16)*e7 + (-1/24)*e8 + (-1/24)*e9 + (1/48)*e11 + (1/48)*e15 + (1/48)*e17 + (1/48)*e20 + (1/48)*e21
  have p_a22_b23 : a22 * b23 = 0 := by
    linear_combination (5/24)*e0 + (-13/96)*e1 + (-1/8)*e2 + (17/96)*e3 + (1/32)*e4 + (-1/32)*e5 + (-1/96)*e6 + (-1/32)*e7 + (-1/32)*e8 + (-1/32)*e9 + (1/48)*e10 + (-1/24)*e12 + (-1/96)*e13 + (1/96)*e15 + (1/96)*e17 + (1/96)*e20 + (-1/96)*e21 + (1/48)*e23 + (1/96)*e24
  have p_a12_b11 : a12 * b11 = 0 := by
    linear_combination (1/8)*e0 + (1/8)*e1 + (-1/32)*e2 + (-1/32)*e3 + (-1/96)*e4 + (1/96)*e5 + (1/24)*e8 + (1/24)*e10 + (-1/96)*e15 + (1/96)*e17 + (-1/96)*e18 + (-1/96)*e19 + (-1/96)*e20 + (1/96)*e21
  have p_a12_b22 : a12 * b22 = 0 := by
    linear_combination (-1/6)*e0 + (-1/12)*e1 + (7/96)*e2 + (-1/96)*e3 + (-1/96)*e4 + (1/96)*e5 + (-1/24)*e8 + (1/48)*e9 + (-1/16)*e10 + (-1/96)*e15 + (1/96)*e17 + (1/96)*e18 + (1/96)*e19 + (-1/96)*e20 + (1/96)*e21
  have p_a12_b12 : a12 * b12 = 0 := by
    linear_combination (1/8)*e0 + (-1/8)*e1 + (-1/8)*e2 + (1/8)*e3
  have p_a12_b13 : a12 * b13 = 0 := by
    linear_combination (1/8)*e0 + (1/8)*e1 + (-1/8)*e2 + (-1/8)*e3 + (1/16)*e5 + (-1/16)*e12
  have p_a12_b23 : a12 * b23 = 0 := by
    linear_combination (-1/8)*e0 + (1/8)*e1 + (-1/8)*e2 + (1/8)*e3 + (-1/16)*e6 + (1/16)*e11
  have p_a13_b11 : a13 * b11 = 0 := by
    linear_combination (1/8)*e0 + (-1/8)*e1 + (-13/96)*e2 + (13/96)*e3 + (1/24)*e6 + (-1/24)*e11 + (-1/96)*e14 + (-1/96)*e15 + (-1/96)*e17 + (1/96)*e20 + (1/96)*e21 + (1/96)*e22
  have p_a13_b22 : a13 * b22 = 0 := by
    linear_combination (1/24)*e0 + (-1/24)*e1 + (1/4)*e2 + (-1/4)*e3 + (1/48)*e6 + (-1/48)*e11 + (1/48)*e15 + (1/48)*e17 + (-1/48)*e20 + (-1/48)*e21
  have p_a13_b12 : a13 * b12 = 0 := by
    linear_combination (-1/8)*e0 + (-1/8)*e1 + (1/8)*e2 + (1/8)*e3 + (-1/16)*e4 + (1/16)*e12
  have p_a13_b13 : a13 * b13 = 0 := by
    linear_combination (-1/8)*e0 + (1/8)*e1 + (-1/8)*e2 + (1/8)*e3
  have p_a13_b23 : a13 * b23 = 0 := by
    linear_combination (-1/8)*e0 + (1/8)*e1 + (1/8)*e2 + (-1/8)*e3 + (1/16)*e9 + (-1/16)*e10
  have p_a23_b11 : a23 * b11 = 0 := by
    linear_combination (1/24)*e0 + (-1/3)*e1 + (-1/24)*e2 + (1/3)*e3 + (1/48)*e4 + (-1/24)*e5 + (1/48)*e6 + (-1/48)*e7 + (-1/48)*e8 + (-1/48)*e9 + (1/24)*e10 + (1/48)*e12 + (1/48)*e15 + (-1/24)*e16 + (-1/48)*e17 + (1/48)*e20 + (-1/48)*e21 + (1/24)*e23
  have p_a23_b22 : a23 * b22 = 0 := by
    linear_combination (1/12)*e0 + (11/96)*e1 + (1/6)*e2 + (-17/96)*e3 + (1/32)*e4 + (1/96)*e5 + (-1/96)*e6 + (1/96)*e7 + (1/96)*e8 + (1/96)*e9 + (-1/48)*e10 + (1/24)*e12 + (-1/96)*e13 + (-1/96)*e15 + (1/48)*e16 + (1/96)*e17 + (-1/96)*e20 + (1/96)*e21 + (-1/48)*e23 + (-1/96)*e24
  have p_a23_b12 : a23 * b12 = 0 := by
    linear_combination (1/8)*e0 + (-1/8)*e1 + (1/8)*e2 + (-1/8)*e3 + (1/16)*e7 + (-1/16)*e11
  have p_a23_b13 : a23 * b13 = 0 := by
    linear_combination (1/8)*e0 + (-1/8)*e1 + (-1/8)*e2 + (1/8)*e3 + (-1/16)*e8 + (1/16)*e10
  have p_a23_b23 : a23 * b23 = 0 := by
    linear_combination (-1/8)*e0 + (-1/8)*e1 + (1/8)*e2 + (1/8)*e3
  by_cases hA : a11 = 0 ∧ a22 = 0 ∧ a12 = 0 ∧ a13 = 0 ∧ a23 = 0
  · exact Or.inl hA
  · right
    by_contra hB
    apply hA
    have key : ∀ a : ℝ, a * b11 = 0 → a * b22 = 0 → a * b12 = 0 → a * b13 = 0 → a * b23 = 0 →
        a = 0 := by
      intro a h1 h2 h3 h4 h5
      by_contra ha
      exact hB ⟨(mul_eq_zero.1 h1).resolve_left ha, (mul_eq_zero.1 h2).resolve_left ha,
        (mul_eq_zero.1 h3).resolve_left ha, (mul_eq_zero.1 h4).resolve_left ha,
        (mul_eq_zero.1 h5).resolve_left ha⟩
    exact ⟨key _ p_a11_b11 p_a11_b22 p_a11_b12 p_a11_b13 p_a11_b23, key _ p_a22_b11 p_a22_b22 p_a22_b12 p_a22_b13 p_a22_b23, key _ p_a12_b11 p_a12_b22 p_a12_b12 p_a12_b13 p_a12_b23, key _ p_a13_b11 p_a13_b22 p_a13_b12 p_a13_b13 p_a13_b23, key _ p_a23_b11 p_a23_b22 p_a23_b12 p_a23_b13 p_a23_b23⟩

lemma T3_zero (I : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (i j k l : Fin 4) :
    T3 I (Sy 0 0 0 0 0) i j k l = 0 := by
  simp [T3, Sy, Fin.sum_univ_three]

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H2

open OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro R P z1 z2 z3 hP
  change IsClifford R
  obtain ⟨t1, t2, ht⟩ := traces (R := R) hP
  obtain ⟨al, a11, a22, a12, a13, a23, b11, b22, b12, b13, b23, rfl⟩ :=
    normal z1 z2 z3 fun v => (ht v).1
  obtain ⟨κ, hκ⟩ := quad _ _ _ _ _ _ _ _ _ _ _ t2 fun v => (ht v).2
  rcases split hκ with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine cliff K4_skew K4_rel (Sy_symm b11 b22 b12 b13 b23) al fun i j k l => ?_
    rw [F4, T3_zero, zero_add]
  · refine cliff I4_skew I4_rel (Sy_symm a11 a22 a12 a13 a23) al fun i j k l => ?_
    rw [F4, T3_zero, add_zero]
