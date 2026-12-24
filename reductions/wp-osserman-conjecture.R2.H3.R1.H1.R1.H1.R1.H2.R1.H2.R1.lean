import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-
Dimension 16, Jacobi operators that are projections of rank at most 6: Clifford structure.

Proved here: a linear factorization J(u) = M(u) M(u)^T of a projection has orthonormal columns, so the
matrices of the columns are skew, have square -1 and anticommute; polarization gives the tensor.

Remaining hypotheses:
* H1: the linear factorization for rank 6.
* H2: the linear factorization for rank at most 5.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Linear factorization for rank 6 in dimension 16: if the Jacobi operators at the unit vectors are
projections of rank 6, then J(u) is the sum of the squares of six vector fields that are linear in u.
The general proof needs 3 m < n, and here 3 m = 18. -/
def H1 : Prop :=
  ∀ (S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ), 
    ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = 6) →
    ∃ M : Fin 6 → Matrix (Fin 16) (Fin 16) ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        ∑ s, Matrix.vecMulVec ((M s).mulVec u) ((M s).mulVec u)


/-- Linear factorization for rank at most 5 in dimension 16. -/
def H2 : Prop :=
  ∀ (m : ℕ) (S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ), m ≤ 5 →
    ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = m) →
    ∃ M : Fin m → Matrix (Fin 16) (Fin 16) ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        ∑ s, Matrix.vecMulVec ((M s).mulVec u) ((M s).mulVec u)



section Extra

variable {n : ℕ}

/-- An algebraic curvature tensor whose Jacobi operator vanishes on the unit sphere is zero. -/
lemma zero_of_jacobi_zero {D : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, D i j k l = -D j i k l)
    (h3 : ∀ i j k l, D i j k l + D j k i l + D k i j l = 0)
    (h0 : ∀ u : Fin n → ℝ, ∑ a, u a * u a = 1 → ∀ i l, ∑ j, ∑ k, u j * u k * D i j k l = 0)
    (i j k l : Fin n) : D i j k l = 0 := by
  have hv : ∀ v : Fin n → ℝ, ∀ i l, ∑ a, ∑ b, v a * v b * D i a b l = 0 := by
    intro v i l
    by_cases hz : ∑ a, v a * v a = 0
    · have hv0 : ∀ a, v a = 0 := fun a => mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg (v a)).1 hz a
          (Finset.mem_univ a))
      simp [hv0]
    · have hp : 0 < ∑ a, v a * v a :=
        lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg (v a)) (Ne.symm hz)
      set q := ∑ a, v a * v a with hq
      have hs : (Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ = q⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hp.le]
      have e1 : ∀ a b, ((Real.sqrt q)⁻¹ * v a) * ((Real.sqrt q)⁻¹ * v b) = q⁻¹ * (v a * v b) := by
        intro a b
        rw [← hs]
        ring
      have h := h0 (fun a => (Real.sqrt q)⁻¹ * v a) (by
        simp only [e1, ← Finset.mul_sum, ← hq]
        exact inv_mul_cancel₀ hp.ne') i l
      simp only [e1, mul_assoc q⁻¹, ← Finset.mul_sum] at h
      exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hp.ne')
  have hp : ∀ i a b l, D i a b l + D i b a l = 0 := by
    intro i a b l
    have e1 := hv (fun x => (if x = a then (1 : ℝ) else 0) + (if x = b then 1 else 0)) i l
    have e2 := hv (fun x => if x = a then (1 : ℝ) else 0) i l
    have e3 := hv (fun x => if x = b then (1 : ℝ) else 0) i l
    have s1 : ∑ x, ∑ y, ((if x = a then (1 : ℝ) else 0) * (if y = b then 1 else 0) +
        (if x = b then 1 else 0) * (if y = a then 1 else 0)) * D i x y l =
        ∑ x, ∑ y, ((if x = a then (1 : ℝ) else 0) + (if x = b then 1 else 0)) *
          ((if y = a then 1 else 0) + (if y = b then 1 else 0)) * D i x y l -
        ∑ x, ∑ y, (if x = a then (1 : ℝ) else 0) * (if y = a then 1 else 0) * D i x y l -
        ∑ x, ∑ y, (if x = b then (1 : ℝ) else 0) * (if y = b then 1 else 0) * D i x y l := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have s2 : ∑ x, ∑ y, ((if x = a then (1 : ℝ) else 0) * (if y = b then 1 else 0) +
        (if x = b then 1 else 0) * (if y = a then 1 else 0)) * D i x y l =
        D i a b l + D i b a l := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one,
        mul_zero]
      simp
    rw [← s2, s1, e1, e2, e3]
    ring
  linarith [hp i j k l, hp j i k l, h3 i j k l, h1 k i j l, h1 j i k l]

lemma cliffTensor_skew1 {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {CT : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hCT : ∀ i j k l, CT i j k l =
      a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (hJ : ∀ s, (J s).transpose = -J s) (i j k l : Fin n) :
    CT i j k l = -CT j i k l := by
  have hs : ∀ s x y, J s y x = -J s x y := fun s x y => by
    have := congrFun (congrFun (hJ s) x) y
    simpa using this
  rw [hCT i j k l, hCT j i k l]
  have hsum : ∑ s, c s * (J s j l * J s i k - J s i l * J s j k - 2 * (J s j i * J s k l)) =
      -∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hs s i j]
    ring
  linarith

lemma cliffTensor_bianchi {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {CT : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hCT : ∀ i j k l, CT i j k l =
      a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (hJ : ∀ s, (J s).transpose = -J s) (i j k l : Fin n) :
    CT i j k l + CT j k i l + CT k i j l = 0 := by
  have hs : ∀ s x y, J s y x = -J s x y := fun s x y => by
    have := congrFun (congrFun (hJ s) x) y
    simpa using this
  have h0 : ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
    ((if j = l then 1 else 0) * (if k = i then 1 else 0) -
      (if k = l then 1 else 0) * (if j = i then 1 else 0)) +
    ((if k = l then 1 else 0) * (if i = j then 1 else 0) -
      (if i = l then 1 else 0) * (if k = j then 1 else 0)) = 0 := by
    have e1 : (if k = i then (1 : ℝ) else 0) = if i = k then 1 else 0 := by simp [eq_comm]
    have e2 : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by simp [eq_comm]
    have e3 : (if k = j then (1 : ℝ) else 0) = if j = k then 1 else 0 := by simp [eq_comm]
    rw [e1, e2, e3]
    ring
  have hsum : ∑ s, (c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) +
      c s * (J s j l * J s k i - J s k l * J s j i - 2 * (J s j k * J s i l)) +
      c s * (J s k l * J s i j - J s i l * J s k j - 2 * (J s k i * J s j l))) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [hs s i k, hs s i j, hs s j k]
    ring
  rw [hCT i j k l, hCT j k i l, hCT k i j l]
  have hsum' : (∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) +
      (∑ s, c s * (J s j l * J s k i - J s k l * J s j i - 2 * (J s j k * J s i l))) +
      (∑ s, c s * (J s k l * J s i j - J s i l * J s k j - 2 * (J s k i * J s j l))) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact hsum
  linear_combination a * h0 + hsum'

lemma cliffTensor_jacobi {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {CT : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hCT : ∀ i j k l, CT i j k l =
      a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (hJ : ∀ s, (J s).transpose = -J s) {u : Fin n → ℝ} (hu : ∑ x, u x * u x = 1) (l i : Fin n) :
    ∑ j, ∑ k, u j * u k * CT i j k l =
      (a • (1 - Matrix.vecMulVec u u) +
        ∑ s, (3 * c s) • Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u)) l i := by
  have hs : ∀ s x y, J s y x = -J s x y := fun s x y => by
    have := congrFun (congrFun (hJ s) x) y
    simpa using this
  have hsc : ∑ j, ∑ k, u j * u k * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) =
      (if l = i then 1 else 0) - u l * u i := by
    have e0 : (if i = l then (1 : ℝ) else 0) = if l = i then 1 else 0 := by simp [eq_comm]
    rw [e0]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have t1 : ∑ j, ∑ k, u j * u k * ((if l = i then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
        if l = i then 1 else 0 := by
      have : ∀ j, ∑ k, u j * u k * ((if l = i then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
          (if l = i then 1 else 0) * (u j * u j) := by
        intro j
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        split_ifs <;> ring
      simp only [this, ← Finset.mul_sum, hu, mul_one]
    have t2 : ∑ j, ∑ k, u j * u k * ((if j = l then (1 : ℝ) else 0) * (if i = k then 1 else 0)) =
        u l * u i := by
      have : ∀ j, ∑ k, u j * u k * ((if j = l then (1 : ℝ) else 0) * (if i = k then 1 else 0)) =
          if j = l then u j * u i else 0 := by
        intro j
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [t1, t2]
  have hJs : ∀ s, ∑ j, ∑ k, u j * u k *
      (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
      3 * ((J s).mulVec u l * (J s).mulVec u i) := by
    intro s
    have q1 : ∑ j, ∑ k, u j * u k * J s j k = 0 := by
      have eqneg : ∑ j, ∑ k, u j * u k * J s j k = -∑ j, ∑ k, u j * u k * J s j k := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hs s j k]
        ring
      linarith
    have q2 : ∑ j, ∑ k, u j * u k * (J s j l * J s i k) =
        -((J s).mulVec u l * (J s).mulVec u i) := by
      simp only [Matrix.mulVec, dotProduct]
      have : ∀ j, ∑ k, u j * u k * (J s j l * J s i k) =
          (-J s l j * u j) * ∑ k, J s i k * u k := by
        intro j
        rw [Finset.mul_sum, hs s l j]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [this, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
    have q3 : ∑ j, ∑ k, u j * u k * (J s i j * J s k l) =
        -((J s).mulVec u l * (J s).mulVec u i) := by
      simp only [Matrix.mulVec, dotProduct]
      have : ∀ j, ∑ k, u j * u k * (J s i j * J s k l) =
          (J s i j * u j) * ∑ k, (-J s l k * u k) := by
        intro j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hs s l k]
        ring
      simp only [this, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      ring
    have split_s : ∑ j, ∑ k, u j * u k *
        (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
        J s i l * (∑ j, ∑ k, u j * u k * J s j k) -
        (∑ j, ∑ k, u j * u k * (J s j l * J s i k)) -
        2 * (∑ j, ∑ k, u j * u k * (J s i j * J s k l)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [split_s, q1, q2, q3]
    ring
  simp only [hCT]
  have lhs_eq : ∑ j, ∑ k, u j * u k *
      (a * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) =
      a * (∑ j, ∑ k, u j * u k * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0))) +
      ∑ s, c s * (∑ j, ∑ k, u j * u k *
        (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
  rw [lhs_eq, hsc]
  simp only [hJs, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

open Matrix

lemma skew_dot {A : Matrix (Fin 16) (Fin 16) ℝ} (hA : A.transpose = -A) (x y : Fin 16 → ℝ) :
    A.mulVec x ⬝ᵥ y = -(x ⬝ᵥ A.mulVec y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct, neg_neg]

/-- Skew matrices with orthogonal values anticommute. -/
lemma anti {A B : Matrix (Fin 16) (Fin 16) ℝ} (hA : A.transpose = -A) (hB : B.transpose = -B)
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → A.mulVec u ⬝ᵥ B.mulVec u = 0) :
    A * B = -(B * A) := by
  have h0 : ∀ u : Fin 16 → ℝ, A.mulVec u ⬝ᵥ B.mulVec u = 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
      fun h => hu (dotProduct_self_eq_zero.1 h.symm)
    have hr := (Real.sqrt_pos.2 hp).ne'
    have h1 := h ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) (by
      change ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) ⬝ᵥ ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne'])
    rw [mulVec_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have hi := inv_ne_zero hr
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hi)).resolve_left hi
  have h2 : ∀ u v : Fin 16 → ℝ, A.mulVec u ⬝ᵥ B.mulVec v + A.mulVec v ⬝ᵥ B.mulVec u = 0 := by
    intro u v
    have := h0 (u + v)
    rw [mulVec_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h0 u, h0 v] at this
    linarith
  ext i j
  have h3 := h2 (Pi.single i 1) (Pi.single j 1)
  have a1 : ∀ x y, A x y = -A y x := fun x y => by
    have := congrFun (congrFun hA y) x; simpa using this
  have b1 : ∀ x y, B x y = -B y x := fun x y => by
    have := congrFun (congrFun hB y) x; simpa using this
  simp only [mulVec_single_one, dotProduct, col_apply] at h3
  rw [Matrix.neg_apply, mul_apply, mul_apply]
  have e1 : ∑ x, A i x * B x j = -∑ x, A x i * B x j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [a1 i x]; ring
  have e2 : ∑ x, B i x * A x j = -∑ x, A x j * B x i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [b1 i x]; ring
  rw [e1, e2]; linarith

end Extra

open Matrix in
theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h6 h5 m S hm hS hP
  obtain ⟨M, hM⟩ : ∃ M : Fin m → Matrix (Fin 16) (Fin 16) ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        ∑ s, vecMulVec ((M s).mulVec u) ((M s).mulVec u) := by
    rcases Nat.lt_or_ge 5 m with h | h
    · obtain rfl : m = 6 := by omega
      exact h6 S hS (fun u hu => ⟨(hP u hu).1, by rw [(hP u hu).2]; norm_num⟩)
    · exact h5 m S h hS hP
  -- orthonormal values
  have gram : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∀ s t,
      (M s).mulVec u ⬝ᵥ (M t).mulVec u = if s = t then 1 else 0 := by
    intro u hu
    obtain ⟨p1, p2⟩ := hP u hu
    rw [hM u hu] at p1 p2
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 16) (Fin m) ℝ, B = Matrix.of fun i s => (M s).mulVec u i :=
      ⟨_, rfl⟩
    have e : ∑ s, vecMulVec ((M s).mulVec u) ((M s).mulVec u) = B * B.transpose := by
      ext i j
      simp only [Matrix.sum_apply, vecMulVec_apply, mul_apply, transpose_apply, hB, of_apply]
    rw [e] at p1 p2
    -- the Gram matrix G has G * G * G = G * G and trace m, so the norm of 1 - G is zero
    obtain ⟨G, hG⟩ : ∃ G, G = B.transpose * B := ⟨_, rfl⟩
    have g1 : G.transpose = G := by rw [hG, transpose_mul, transpose_transpose]
    have g2 : G * G * G = G * G := by
      have := congrArg (fun X => B.transpose * X * B) p1
      simp only [Matrix.mul_assoc] at this
      rw [hG]; simp only [Matrix.mul_assoc]; exact this
    have g3 : G.trace = m := by rw [hG, trace_mul_comm]; exact p2
    have g4 : (G * G).trace = m := by
      rw [← p2, ← p1, hG]
      rw [show B.transpose * B * (B.transpose * B) = B.transpose * (B * B.transpose * B) by
        simp only [Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have g5 : ((1 - G) * (1 - G).transpose).trace = 0 := by
      have e2 : (1 - G) * (1 - G) = 1 - G - G + G * G := by noncomm_ring
      rw [transpose_sub, transpose_one, g1, e2, trace_add, trace_sub, trace_sub, trace_one, g3, g4,
        Fintype.card_fin]
      ring
    have g6 : ∀ s t, (1 - G) s t = 0 := by
      intro s t
      simp only [trace, diag_apply, mul_apply, transpose_apply] at g5
      have a1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg ((1 - G) i j)).1 g5 s (Finset.mem_univ s)
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_self_nonneg ((1 - G) s j)).1 a1 t (Finset.mem_univ t))
    intro s t
    have := g6 s t
    rw [Matrix.sub_apply, one_apply, hG, mul_apply] at this
    simp only [transpose_apply, hB, of_apply] at this
    simp only [dotProduct]
    linarith
  have scale : ∀ u : Fin 16 → ℝ, u ≠ 0 → ∃ (r : ℝ) (v : Fin 16 → ℝ), r ≠ 0 ∧
      ∑ i, v i * v i = 1 ∧ u = r • v := by
    intro u hu
    have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
      fun h => hu (dotProduct_self_eq_zero.1 h.symm)
    have hs : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    refine ⟨Real.sqrt (u ⬝ᵥ u), (Real.sqrt (u ⬝ᵥ u))⁻¹ • u, hs, ?_, ?_⟩
    · change ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) ⬝ᵥ ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  have skew0 : ∀ s (u : Fin 16 → ℝ), ∑ i, u i * u i = 1 → (M s).mulVec u ⬝ᵥ u = 0 := by
    intro s u hu
    have hz : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec u = 0 := by
      ext l
      simp only [mulVec, dotProduct, of_apply, Pi.zero_apply, Finset.sum_mul]
      have e : ∑ i, ∑ j, ∑ k, u j * u k * S i j k l * u i =
          -∑ i, ∑ j, ∑ k, u j * u k * S i j k l * u i := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [hS.1 j i k l]
        ring
      linarith
    rw [hM u hu, sum_mulVec] at hz
    have h1 := congrArg (fun x => (M s).mulVec u ⬝ᵥ x) hz
    simp only [vecMulVec_mulVec, dotProduct_sum, dotProduct_zero, op_smul_eq_smul,
      dotProduct_smul, gram u hu, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    exact h1
  have skewA : ∀ s (u : Fin 16 → ℝ), (M s).mulVec u ⬝ᵥ u = 0 := by
    intro s u
    by_cases hu : u = 0
    · subst hu; simp
    obtain ⟨r, v, -, hv, rfl⟩ := scale u hu
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, skew0 s v hv, smul_zero, smul_zero]
  have hsk : ∀ s, (M s).transpose = -M s := by
    intro s
    ext i j
    have a := skewA s (Pi.single i 1 + Pi.single j 1)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, skewA, skewA] at a
    simp at a
    rw [transpose_apply, Matrix.neg_apply]
    linarith
  have hsq : ∀ s, M s * M s = -1 := by
    intro s
    have key : ∀ x y : Fin 16 → ℝ, (M s).mulVec x ⬝ᵥ (M s).mulVec y = x ⬝ᵥ y := by
      have q : ∀ u : Fin 16 → ℝ, (M s).mulVec u ⬝ᵥ (M s).mulVec u = u ⬝ᵥ u := by
        intro u
        by_cases hu : u = 0
        · subst hu; simp
        obtain ⟨r, v, -, hv, rfl⟩ := scale u hu
        have hv' : v ⬝ᵥ v = 1 := hv
        rw [mulVec_smul, smul_dotProduct, dotProduct_smul, gram v hv, if_pos rfl, smul_dotProduct,
          dotProduct_smul, hv']
      intro x y
      have a := q (x + y)
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct,
        dotProduct_add, dotProduct_add, q x, q y, dotProduct_comm ((M s).mulVec y),
        dotProduct_comm y x] at a
      linarith
    ext i j
    have a := key (Pi.single i 1) (Pi.single j 1)
    rw [skew_dot (hsk s), mulVec_mulVec] at a
    simp [Pi.single_apply] at a
    rw [Matrix.neg_apply, one_apply]
    simp only [eq_comm (a := i) (b := j)] at a ⊢
    linarith
  have hac : ∀ s t, s ≠ t → M s * M t = -(M t * M s) := fun s t hst =>
    anti (hsk s) (hsk t) fun u hu => by rw [gram u hu, if_neg hst]
  refine ⟨M, hsk, hsq, hac, fun i j k l => ?_⟩
  obtain ⟨CT, hCT⟩ : ∃ CT : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ i j k l, CT i j k l =
      0 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) + ∑ s, 1 / 3 * (M s i l * M s j k - M s j l * M s i k - 2 * (M s i j * M s k l)) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have e0 : S i j k l = CT i j k l := by
    refine sub_eq_zero.1 (zero_of_jacobi_zero (D := fun p q r s => S p q r s - CT p q r s)
      (fun p q r s => by
        linarith [hS.1 p q r s, cliffTensor_skew1 0 (fun _ => 1 / 3) M hCT hsk p q r s])
      (fun p q r s => by
        linarith [hS.2.2 p q r s, cliffTensor_bianchi 0 (fun _ => 1 / 3) M hCT hsk p q r s])
      (fun u hu p s => ?_) i j k l)
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 := congrFun (congrFun (hM u hu) s) p
    have e2 := cliffTensor_jacobi 0 (fun _ => 1 / 3) M hCT hsk hu s p
    rw [Matrix.of_apply] at e1
    rw [e1, e2]
    simp
  rw [e0, hCT, ← Finset.mul_sum]
  ring

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
