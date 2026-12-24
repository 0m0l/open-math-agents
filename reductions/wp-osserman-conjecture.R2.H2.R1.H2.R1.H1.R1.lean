import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1
import Mathlib

/-
Even dimension n >= 6, different from 16: algebraic Osserman curvature tensors have a Clifford
structure.

Proved here:
* any linear combination of the constant-curvature tensor and Clifford complex-structure tensors
  satisfies all algebraic curvature symmetries and has Jacobi operator
  a (1 - u u^T) + sum_s 3 c_s (J_s u)(J_s u)^T on the unit sphere;
* polarization and the first Bianchi identity uniquely determine an algebraic curvature tensor from
  its Jacobi operators on the unit sphere, reducing the 4-tensor Clifford identity in every
  dimension to decomposing the Jacobi operator into pairwise orthogonal homogeneous quadratic
  rank-1 tangent projections together with quadratic Hurwitz-Clifford reconstruction (H1);
* in every dimension n = 4 k + 2 >= 6 (Chi 1988), spectral projection decomposition of the Jacobi
  operator together with Steenrod's tangent plane obstruction on S^{4k+1} (H2) collapses the
  nonzero Jacobi spectrum to at most one nontrivial rank-1 eigenspace, whose projection is
  explicitly expressed as a symmetric bilinear form in u, closing the entire n % 4 = 2 regime from
  H1 and H2.

Remaining hypotheses:
* H1: quadratic Hurwitz-Clifford reconstruction of anticommuting skew orthogonal complex structures
  from pairwise orthogonal symmetric bilinear rank-1 tangent projections.
* H2: Steenrod's tangent plane obstruction on S^{4k+1} (n >= 6, n % 4 = 2): no continuous field of
  tangent r-planes for 2 <= r and 2 r + 2 <= n.
* H3: dimension n = 8 (Nikolayevsky 2004): Jacobi decomposition of an 8-dimensional algebraic
  Osserman curvature tensor into pairwise orthogonal quadratic rank-1 tangent projections.
* H4: dimensions n >= 12, n % 4 = 0, n != 16 (Nikolayevsky 2005): Jacobi decomposition of an
  algebraic Osserman curvature tensor into pairwise orthogonal quadratic rank-1 tangent projections.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1

open scoped BigOperators

/-- Pairwise orthogonal homogeneous quadratic rank-1 tangent projections on Euclidean space are
realized by anticommuting skew-symmetric orthogonal complex structures. -/
def H1 : Prop :=
  ∀ (n m : ℕ), 2 ≤ n →
    ∀ (B : Fin m → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
    (∀ s x y, B s x y = B s y x) →
    (∀ s (r : ℝ) x y, B s (fun i => r * x i) y = r • B s x y) →
    (∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z) →
    (∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u) →
    (∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u) →
    (∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0) →
    (∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1) →
    (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0) →
    ∃ J : Fin m → Matrix (Fin n) (Fin n) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ s u, ∑ i, u i * u i = 1 →
        B s u u = Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u)

/-- Steenrod's tangent plane theorem on spheres of dimension 4 k + 1: for n >= 6 with n % 4 = 2,
the unit sphere in R^n admits no continuous orthogonal tangent projection field of rank r with
2 <= r and 2 r + 2 <= n. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 4 = 2 → ∀ r : ℕ, 2 ≤ r → 2 * r + 2 ≤ n →
    ∀ Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) →
    ¬ ∀ u, ∑ i, u i * u i = 1 → (Q u).trace = r

/-- Nikolayevsky's 8-dimensional algebraic Osserman decomposition: on R^8, the Jacobi operator of
an algebraic Osserman curvature tensor decomposes on the unit sphere into a scalar tangent part and
pairwise orthogonal homogeneous quadratic rank-1 tangent projections. -/
def H3 : Prop :=
  ∀ (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (P : Polynomial ℝ),
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
    ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ)
      (B : Fin m → (Fin 8 → ℝ) → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ),
      (∀ s x y, B s x y = B s y x) ∧
      (∀ s (r : ℝ) x y, B s (fun i => r * x i) y = r • B s x y) ∧
      (∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1) ∧
      (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
          a • (1 - Matrix.vecMulVec u u) + ∑ s, (3 * c s) • B s u u

/-- Nikolayevsky's algebraic Osserman decomposition in dimensions n >= 12 divisible by 4 and
different from 16: the Jacobi operator decomposes on the unit sphere into a scalar tangent part and
pairwise orthogonal homogeneous quadratic rank-1 tangent projections. -/
def H4 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n % 4 = 0 → n ≠ 16 →
    ∀ (R : Fin n → Fin n → Fin n → Fin n → ℝ) (P : Polynomial ℝ),
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
    ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ)
      (B : Fin m → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      (∀ s x y, B s x y = B s y x) ∧
      (∀ s (r : ℝ) x y, B s (fun i => r * x i) y = r • B s x y) ∧
      (∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1) ∧
      (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0) ∧
      ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
          a • (1 - Matrix.vecMulVec u u) + ∑ s, (3 * c s) • B s u u

section AlgebraicEngine

variable {n : ℕ}

/-- Pair symmetry of an algebraic curvature tensor. -/
lemma pair_symm {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin n) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 i l j k]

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

/-- H1 together with a Jacobi decomposition into quadratic rank-1 tangent projections gives a
Clifford structure on the curvature tensor R. -/
lemma clifford_of_bilinear (hH1 : H1) (hn : 2 ≤ n)
    {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    {m : ℕ} {a : ℝ} {c : Fin m → ℝ}
    {B : Fin m → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (b1 : ∀ s x y, B s x y = B s y x)
    (b2 : ∀ s (r : ℝ) x y, B s (fun i => r * x i) y = r • B s x y)
    (b3 : ∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z)
    (b4 : ∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u)
    (b5 : ∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u)
    (b6 : ∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0)
    (b7 : ∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1)
    (b8 : ∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0)
    (hM : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        a • (1 - Matrix.vecMulVec u u) + ∑ s, (3 * c s) • B s u u) :
    ∃ (m' : ℕ) (a' : ℝ) (c' : Fin m' → ℝ) (J : Fin m' → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a' * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c' s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
  obtain ⟨J, hJ1, hJ2, hJ3, hJB⟩ := hH1 n m hn B b1 b2 b3 b4 b5 b6 b7 b8
  refine ⟨m, a, c, J, hJ1, hJ2, hJ3, fun i j k l => ?_⟩
  let CT : Fin n → Fin n → Fin n → Fin n → ℝ := fun p q r s =>
    a * ((if p = s then 1 else 0) * (if q = r then 1 else 0) -
      (if q = s then 1 else 0) * (if p = r then 1 else 0)) +
    ∑ t, c t * (J t p s * J t q r - J t q s * J t p r - 2 * (J t p q * J t r s))
  have hCT : ∀ p q r s, CT p q r s =
      a * ((if p = s then 1 else 0) * (if q = r then 1 else 0) -
        (if q = s then 1 else 0) * (if p = r then 1 else 0)) +
      ∑ t, c t * (J t p s * J t q r - J t q s * J t p r - 2 * (J t p q * J t r s)) :=
    fun _ _ _ _ => rfl
  have hD0 : R i j k l - CT i j k l = 0 := by
    refine zero_of_jacobi_zero (D := fun p q r s => R p q r s - CT p q r s)
      (fun p q r s => by linarith [h1 p q r s, cliffTensor_skew1 a c J hCT hJ1 p q r s])
      (fun p q r s => by linarith [h3 p q r s, cliffTensor_bianchi a c J hCT hJ1 p q r s])
      (fun u hu p s => ?_) i j k l
    simp only [mul_sub, Finset.sum_sub_distrib]
    have eR : ∑ q, ∑ r, u q * u r * R p q r s =
        (Matrix.of fun l' i' => ∑ q, ∑ r, u q * u r * R i' q r l') s p := rfl
    rw [eR, hM u hu, cliffTensor_jacobi a c J hCT hJ1 hu s p]
    have hsum_eq : ∑ t, (3 * c t) • B t u u =
        ∑ t, (3 * c t) • Matrix.vecMulVec ((J t).mulVec u) ((J t).mulVec u) :=
      Finset.sum_congr rfl fun t _ => by rw [hJB t u hu]
    rw [hsum_eq, sub_self]
  exact sub_eq_zero.1 hD0

end AlgebraicEngine

section SpectralCollapse

variable {n : ℕ}

/-- Orthogonal diagonalization of a real symmetric matrix. -/
lemma spec {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) :
    ∃ (V : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), V.transpose * V = 1 ∧ V * V.transpose = 1 ∧
      A = V * Matrix.diagonal d * V.transpose ∧
      A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i)) := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  have hs : star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_, ?_⟩
  · rw [← hs]; exact Unitary.coe_star_mul_self _
  · rw [← hs]; exact Unitary.coe_mul_star_self _
  · rw [← hs]
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  · exact hH.charpoly_eq

lemma pow_conj {V : Matrix (Fin n) (Fin n) ℝ} (h1 : V.transpose * V = 1)
    (h2 : V * V.transpose = 1) (d : Fin n → ℝ) (k : ℕ) :
    (V * Matrix.diagonal d * V.transpose) ^ k =
      V * Matrix.diagonal (fun i => d i ^ k) * V.transpose := by
  induction k with
  | zero => simp [h2]
  | succ k ih =>
    rw [pow_succ, ih]
    have : V * Matrix.diagonal (fun i => d i ^ k) * V.transpose *
        (V * Matrix.diagonal d * V.transpose) =
        V * Matrix.diagonal (fun i => d i ^ k) * (V.transpose * V) *
          (Matrix.diagonal d * V.transpose) := by
      simp only [Matrix.mul_assoc]
    rw [this, h1, Matrix.mul_one]
    have e : V * Matrix.diagonal (fun i => d i ^ k) * (Matrix.diagonal d * V.transpose) =
        V * (Matrix.diagonal (fun i => d i ^ k) * Matrix.diagonal d) * V.transpose := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.diagonal_mul_diagonal]
    simp only [pow_succ]

lemma aeval_conj {V : Matrix (Fin n) (Fin n) ℝ} (h1 : V.transpose * V = 1)
    (h2 : V * V.transpose = 1) (d : Fin n → ℝ) (q : Polynomial ℝ) :
    Polynomial.aeval (V * Matrix.diagonal d * V.transpose) q =
      V * Matrix.diagonal (fun i => q.eval (d i)) * V.transpose := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    simp only [Polynomial.eval_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, pow_conj h1 h2, ← Algebra.smul_def]
    have : (Matrix.diagonal fun i => (Polynomial.monomial k a).eval (d i)) =
        a • Matrix.diagonal (fun i => d i ^ k) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this, Matrix.mul_smul, Matrix.smul_mul]

lemma trace_sq {E : Matrix (Fin n) (Fin n) ℝ} (h1 : E.transpose = E) (h2 : E * E = E) :
    E.trace = ∑ i, ∑ j, E i j * E i j := by
  conv_lhs => rw [← h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : E j i = E i j := by
    conv_lhs => rw [← h1]
    rfl
  rw [this]

lemma eq_zero_of_proj_trace_zero {E : Matrix (Fin n) (Fin n) ℝ} (h1 : E.transpose = E)
    (h2 : E * E = E) (ht : E.trace = 0) : E = 0 := by
  rw [trace_sq h1 h2] at ht
  ext i j
  have a1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (E i j)).1 ht i (Finset.mem_univ i)
  have a2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_self_nonneg (E i j)).1 a1 j (Finset.mem_univ j)
  exact mul_self_eq_zero.1 a2

/-- The projection complementary to a tangent projection inside the tangent space. -/
lemma compl {Q : Matrix (Fin n) (Fin n) ℝ} {u : Fin n → ℝ} (hu : ∑ i, u i * u i = 1)
    (h1 : Q.transpose = Q) (h2 : Q * Q = Q) (h3 : Q.mulVec u = 0) :
    (1 - Matrix.vecMulVec u u - Q).transpose = 1 - Matrix.vecMulVec u u - Q ∧
    (1 - Matrix.vecMulVec u u - Q) * (1 - Matrix.vecMulVec u u - Q) =
      1 - Matrix.vecMulVec u u - Q ∧
    (1 - Matrix.vecMulVec u u - Q).mulVec u = 0 ∧
    (1 - Matrix.vecMulVec u u - Q).trace = n - 1 - Q.trace := by
  have hu' : dotProduct u u = 1 := hu
  have h4 : Matrix.vecMul u Q = 0 := by
    rw [← Matrix.mulVec_transpose, h1, h3]
  have a1 : Q * Matrix.vecMulVec u u = 0 := by
    rw [Matrix.mul_vecMulVec, h3]
    ext i j; simp [Matrix.vecMulVec_apply]
  have a2 : Matrix.vecMulVec u u * Q = 0 := by
    rw [Matrix.vecMulVec_mul, h4]
    ext i j; simp [Matrix.vecMulVec_apply]
  have a3 : Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hu', one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_sub, h1, Matrix.transpose_one]
    congr 2; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, a1, a2, a3, h2]
    abel
  · rw [Matrix.sub_mulVec, Matrix.sub_mulVec, h3, Matrix.one_mulVec]
    funext i
    have : (Matrix.vecMulVec u u).mulVec u i = u i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum, hu,
        mul_one]
    simp [this]
  · rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    have : (Matrix.vecMulVec u u).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, hu]
    rw [this]

/-- Lagrange spectral decomposition of a symmetric matrix over its nonzero eigenvalues. -/
lemma spec_decomp {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) :
    A.charpoly.roots.card = n ∧
    (∀ t ∈ A.charpoly.roots.toFinset,
      let Q := Polynomial.aeval A (Lagrange.basis A.charpoly.roots.toFinset id t)
      Q.transpose = Q ∧ Q * Q = Q ∧ A * Q = t • Q ∧ Q * A = t • Q ∧
        Q.trace = (A.charpoly.roots.count t : ℝ)) ∧
    (∀ s ∈ A.charpoly.roots.toFinset, ∀ t ∈ A.charpoly.roots.toFinset, s ≠ t →
      Polynomial.aeval A (Lagrange.basis A.charpoly.roots.toFinset id s) *
        Polynomial.aeval A (Lagrange.basis A.charpoly.roots.toFinset id t) = 0) ∧
    A = ∑ t ∈ A.charpoly.roots.toFinset.erase 0,
      t • Polynomial.aeval A (Lagrange.basis A.charpoly.roots.toFinset id t) := by
  obtain ⟨V, d, h1, h2, hAd, hP⟩ := spec hA
  have hroots : A.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hP]
    have := Polynomial.roots_multiset_prod_X_sub_C (Multiset.map d Finset.univ.val)
    rw [Multiset.map_map] at this
    exact this
  have hcard : A.charpoly.roots.card = n := by
    rw [hroots, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ i, d i ∈ A.charpoly.roots.toFinset := fun i => by
    rw [Multiset.mem_toFinset, hroots]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have hbas : ∀ t ∈ A.charpoly.roots.toFinset, ∀ i,
      (Lagrange.basis A.charpoly.roots.toFinset id t).eval (d i) =
        if d i = t then 1 else 0 := by
    intro t ht i
    split_ifs with h
    · rw [h]; exact Lagrange.eval_basis_self (v := id) (Set.injOn_id _) ht
    · exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm h) (hmem i)
  have hae : ∀ t ∈ A.charpoly.roots.toFinset,
      Polynomial.aeval A (Lagrange.basis A.charpoly.roots.toFinset id t) =
        V * Matrix.diagonal (fun i => if d i = t then (1 : ℝ) else 0) * V.transpose := by
    intro t ht
    have hA_ae := aeval_conj h1 h2 d (Lagrange.basis A.charpoly.roots.toFinset id t)
    rw [← hAd] at hA_ae
    rw [hA_ae]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact hbas t ht i
    · simp [hij]
  have hmul : ∀ a b : Fin n → ℝ,
      (V * Matrix.diagonal a * V.transpose) * (V * Matrix.diagonal b * V.transpose) =
        V * Matrix.diagonal (fun i => a i * b i) * V.transpose := by
    intro a b
    have : (V * Matrix.diagonal a * V.transpose) * (V * Matrix.diagonal b * V.transpose) =
        V * Matrix.diagonal a * (V.transpose * V) * (Matrix.diagonal b * V.transpose) := by
      simp only [Matrix.mul_assoc]
    rw [this, h1, Matrix.mul_one, ← Matrix.diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
  refine ⟨hcard, ?_, ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [hae t ht]
    have hsm : t • (V * Matrix.diagonal (fun i => if d i = t then (1 : ℝ) else 0) * V.transpose) =
        V * Matrix.diagonal (fun i => t * if d i = t then (1 : ℝ) else 0) * V.transpose := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    · rw [hmul]; congr 3; funext i; split_ifs <;> simp
    · conv_lhs => rw [hAd]
      rw [hmul, hsm]; congr 3; funext i; split_ifs with h <;> simp [h]
    · conv_rhs => rw [hsm]
      conv_lhs => rhs; rw [hAd]
      rw [hmul]; congr 3; funext i; split_ifs with h <;> simp [h, mul_comm]
    · rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one,
        Matrix.trace_diagonal, hroots, Finset.sum_boole, Multiset.count_map]
      simp only [Finset.card, Finset.filter_val, eq_comm]
  · intro s hs t ht hst
    rw [hae s hs, hae t ht, hmul]
    have : (fun i => (if d i = s then (1 : ℝ) else 0) * (if d i = t then 1 else 0)) =
        fun _ => (0 : ℝ) := by
      funext i
      split_ifs with hds hdt
      · exact absurd (hds.symm.trans hdt) hst
      · ring
      · ring
      · ring
    rw [this]
    have hd0 : Matrix.diagonal (fun _ : Fin n => (0 : ℝ)) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
  · have hsum_diag : ∑ t ∈ A.charpoly.roots.toFinset.erase 0,
        t • (V * Matrix.diagonal (fun i => if d i = t then (1 : ℝ) else 0) * V.transpose) =
        V * Matrix.diagonal d * V.transpose := by
      have step1 : ∀ t ∈ A.charpoly.roots.toFinset.erase 0,
          t • (V * Matrix.diagonal (fun i => if d i = t then (1 : ℝ) else 0) * V.transpose) =
          V * Matrix.diagonal (fun i => if d i = t then t else 0) * V.transpose := by
        intro t _
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
          split_ifs <;> ring
        · simp [Matrix.diagonal_apply_ne _ hij]
      rw [Finset.sum_congr rfl step1, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        by_cases hdi : d i = 0
        · rw [hdi]
          refine Finset.sum_eq_zero fun t ht => if_neg ?_
          exact (Finset.mem_erase.1 ht).1.symm
        · have hmem' : d i ∈ A.charpoly.roots.toFinset.erase 0 :=
            Finset.mem_erase.2 ⟨hdi, hmem i⟩
          rw [Finset.sum_ite_eq_of_mem _ _ _ hmem']
      · simp [Matrix.diagonal_apply_ne _ hij]
    conv_lhs => rw [hAd]
    rw [← hsum_diag]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hae t (Finset.mem_of_mem_erase ht)]

/-- A symmetric matrix annihilating a unit vector has 0 as a characteristic root. -/
lemma zero_mem_roots {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    {u : Fin n → ℝ} (hu : ∑ i, u i * u i = 1) (hAu : A.mulVec u = 0) :
    (0 : ℝ) ∈ A.charpoly.roots := by
  obtain ⟨V, d, h1, h2, hAd, hP⟩ := spec hA
  have hroots : A.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hP]
    have := Polynomial.roots_multiset_prod_X_sub_C (Multiset.map d Finset.univ.val)
    rw [Multiset.map_map] at this
    exact this
  rw [hroots, Multiset.mem_map]
  by_contra hno
  push Not at hno
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => (d i)⁻¹
  have hD : Dinv * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun i => (d i)⁻¹ * d i) = fun _ => (1 : ℝ) := by
      funext i
      exact inv_mul_cancel₀ (fun h0 => hno i (Finset.mem_univ i) h0)
    rw [this, Matrix.diagonal_one]
  have hinv : (V * Dinv * V.transpose) * A = 1 := by
    rw [hAd]
    have : (V * Dinv * V.transpose) * (V * Matrix.diagonal d * V.transpose) =
        V * (Dinv * ((V.transpose * V) * Matrix.diagonal d)) * V.transpose := by
      simp only [Matrix.mul_assoc]
    rw [this, h1, Matrix.one_mul, hD, Matrix.mul_one, h2]
  have hu0 : u = 0 := by
    have := congrArg (fun M => M.mulVec u) hinv
    simpa [← Matrix.mulVec_mulVec, hAu] using this.symm
  rw [hu0] at hu
  simp at hu

/-- Symmetric bilinear polarization of a scalar-plus-Jacobi difference. -/
lemma bilProj_props (R : Fin n → Fin n → Fin n → Fin n → ℝ) (δ a : ℝ)
    {BP : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hBP : ∀ x y, BP x y =
      δ⁻¹ • ((Matrix.of fun l i => (1 / 2 : ℝ) * ∑ j, ∑ k, (x j * y k + y j * x k) * R i j k l) -
        a • ((∑ j, x j * y j) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          (1 / 2 : ℝ) • (Matrix.vecMulVec x y + Matrix.vecMulVec y x)))) :
    (∀ x y, BP x y = BP y x) ∧
    (∀ (r : ℝ) x y, BP (fun i => r * x i) y = r • BP x y) ∧
    (∀ x y z, BP (fun i => x i + y i) z = BP x z + BP y z) ∧
    (∀ u, ∑ i, u i * u i = 1 → BP u u =
      δ⁻¹ • ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
        a • (1 - Matrix.vecMulVec u u))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    ext l i
    simp only [hBP, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
      Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    congr 1; congr 1
    · congr 1; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · congr 1
      have : ∑ j, x j * y j = ∑ j, y j * x j := Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [this]; ring
  · intro r x y
    ext l i
    simp only [hBP, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
      Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have s1 : ∑ j, ∑ k, (r * x j * y k + y j * (r * x k)) * R i j k l =
        r * ∑ j, ∑ k, (x j * y k + y j * x k) * R i j k l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    have s2 : ∑ j, r * x j * y j = r * ∑ j, x j * y j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [s1, s2]
    ring
  · intro x y z
    ext l i
    simp only [hBP, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
      Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have s1 : ∑ j, ∑ k, ((x j + y j) * z k + z j * (x k + y k)) * R i j k l =
        (∑ j, ∑ k, (x j * z k + z j * x k) * R i j k l) +
        (∑ j, ∑ k, (y j * z k + z j * y k) * R i j k l) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have s2 : ∑ j, (x j + y j) * z j = (∑ j, x j * z j) + (∑ j, y j * z j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [s1, s2]
    ring
  · intro u hu
    ext l i
    simp only [hBP, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
      Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul, hu]
    congr 1; congr 1
    · have : (1 / 2 : ℝ) * ∑ j, ∑ k, (u j * u k + u j * u k) * R i j k l =
          ∑ j, ∑ k, u j * u k * R i j k l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      exact this
    · ring

/-- Complete resolution of dimensions n >= 6 with n % 4 = 2 from H1 and H2. -/
lemma case_mod4_eq_2 (hH1 : H1) (hH2 : H2) {n : ℕ} (hn : 6 ≤ n) (hmod : n % 4 = 2)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (P : Polynomial ℝ)
    (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hP : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) :
    ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
  have ps := pair_symm h1 h2 h3
  let M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun u => Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l
  have hMt : ∀ u, (M u).transpose = M u := by
    intro u; ext l i
    simp only [M, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [ps l k j i, h1 j i l k, h2 i j l k]; ring
  have hMu : ∀ u, (M u).mulVec u = 0 := by
    intro u; funext l
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have e : ∑ i, (∑ j, ∑ k, u j * u k * R i j k l) * u i =
        ∑ i, ∑ j, ∑ k, u i * u j * u k * R i j k l := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have e' : ∑ i, ∑ j, ∑ k, u i * u j * u k * R i j k l =
        -∑ i, ∑ j, ∑ k, u i * u j * u k * R i j k l := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [h1 j i k l]; ring
    rw [e]; linarith
  have hMc : Continuous M := by
    refine continuous_matrix fun l i => ?_
    simp only [M, Matrix.of_apply]
    fun_prop
  -- No continuous tangent projection field of rank 2 <= r <= n - 3
  have no_mid_rank : ∀ r : ℕ, 2 ≤ r → r ≤ n - 3 →
      ∀ Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, Continuous Q →
      (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
      (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
      (∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) →
      ¬ ∀ u, ∑ i, u i * u i = 1 → (Q u).trace = r := by
    intro r hr1 hr2 Q hQc q1 q2 q3 q4
    by_cases h2r : 2 * r + 2 ≤ n
    · exact hH2 n hn hmod r hr1 h2r Q hQc.continuousOn q1 q2 q3 q4
    · have hEc : Continuous fun u : Fin n → ℝ => 1 - Matrix.vecMulVec u u - Q u := by
        refine (continuous_const.sub ?_).sub hQc
        refine continuous_matrix fun i j => ?_
        simp only [Matrix.vecMulVec_apply]; fun_prop
      refine hH2 n hn hmod (n - 1 - r) (by omega) (by omega)
        (fun u => 1 - Matrix.vecMulVec u u - Q u) hEc.continuousOn
        (fun u hu => (compl hu (q1 u hu) (q2 u hu) (q3 u hu)).1)
        (fun u hu => (compl hu (q1 u hu) (q2 u hu) (q3 u hu)).2.1)
        (fun u hu => (compl hu (q1 u hu) (q2 u hu) (q3 u hu)).2.2.1) (fun u hu => ?_)
      rw [(compl hu (q1 u hu) (q2 u hu) (q3 u hu)).2.2.2, q4 u hu,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
  -- Reference unit vector u0
  let u0 : Fin n → ℝ := fun a => if a = ⟨0, by omega⟩ then 1 else 0
  have hu0 : ∑ i, u0 i * u0 i = 1 := by simp [u0]
  have hP0 : (0 : ℝ) ∈ P.roots := by
    rw [← hP u0 hu0]
    exact zero_mem_roots (hMt u0) hu0 (hMu u0)
  have hPcard : P.roots.card = n := by
    rw [← hP u0 hu0]
    exact (spec_decomp (hMt u0)).1
  let Snz : Finset ℝ := P.roots.toFinset.erase 0
  let Q : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun t u => Polynomial.aeval (M u) (Lagrange.basis P.roots.toFinset id t)
  have hQc : ∀ t, Continuous (Q t) := fun t =>
    (Lagrange.basis P.roots.toFinset id t).continuous_aeval.comp hMc
  have hQprops : ∀ t ∈ Snz, ∀ u, ∑ i, u i * u i = 1 →
      (Q t u).transpose = Q t u ∧ Q t u * Q t u = Q t u ∧
      (Q t u).mulVec u = 0 ∧ (Q t u).trace = (P.roots.count t : ℝ) := by
    intro t ht u hu
    have ht0 : t ≠ 0 := (Finset.mem_erase.1 ht).1
    have ht' : t ∈ (M u).charpoly.roots.toFinset := by
      rw [hP u hu]; exact Finset.mem_of_mem_erase ht
    have sd := (spec_decomp (hMt u)).2.1 t ht'
    dsimp only at sd
    have hQeq : Polynomial.aeval (M u) (Lagrange.basis (M u).charpoly.roots.toFinset id t) =
        Q t u := by rw [hP u hu]
    rw [hQeq, hP u hu] at sd
    have hQu : (Q t u).mulVec u = 0 := by
      have h := congrArg (fun A => Matrix.mulVec A u) sd.2.2.2.1
      simp only [← Matrix.mulVec_mulVec, hMu u, Matrix.mulVec_zero, Matrix.smul_mulVec] at h
      exact (smul_eq_zero.1 h.symm).resolve_left ht0
    exact ⟨sd.1, sd.2.1, hQu, sd.2.2.2.2⟩
  have hMP : ∀ u, ∑ i, u i * u i = 1 → (M u).charpoly = P := hP
  have hQorth : ∀ s ∈ Snz, ∀ t ∈ Snz, s ≠ t → ∀ u, ∑ i, u i * u i = 1 →
      Q s u * Q t u = 0 := by
    intro s hs t ht hst u hu
    have hs' : s ∈ (M u).charpoly.roots.toFinset := by
      rw [hMP u hu]; exact Finset.mem_of_mem_erase hs
    have ht' : t ∈ (M u).charpoly.roots.toFinset := by
      rw [hMP u hu]; exact Finset.mem_of_mem_erase ht
    have h := (spec_decomp (hMt u)).2.2.1 s hs' t ht' hst
    dsimp only [Q]
    rwa [hMP u hu] at h
  have hMsum : ∀ u, ∑ i, u i * u i = 1 → M u = ∑ t ∈ Snz, t • Q t u := by
    intro u hu
    have h := (spec_decomp (hMt u)).2.2.2
    dsimp only [Q, Snz]
    rwa [hMP u hu] at h
  have hsum_le : ∑ t ∈ Snz, P.roots.count t ≤ n - 1 := by
    have h0mem : (0 : ℝ) ∈ P.roots.toFinset := Multiset.mem_toFinset.2 hP0
    have htot := Multiset.toFinset_sum_count_eq P.roots
    have hnot0 : (0 : ℝ) ∉ P.roots.toFinset.erase 0 := fun h => (Finset.mem_erase.1 h).1 rfl
    rw [hPcard, ← Finset.insert_erase h0mem, Finset.sum_insert hnot0] at htot
    have hc0 : 1 ≤ P.roots.count 0 := Multiset.one_le_count_iff_mem.2 hP0
    dsimp only [Snz]
    omega
  have hcount_dich : ∀ t ∈ Snz, P.roots.count t = 1 ∨ n - 2 ≤ P.roots.count t := by
    intro t ht
    have h1le : 1 ≤ P.roots.count t :=
      Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 (Finset.mem_of_mem_erase ht))
    by_contra hbad
    push Not at hbad
    exact no_mid_rank (P.roots.count t) (by omega) (by omega) (Q t) (hQc t)
      (fun u hu => (hQprops t ht u hu).1) (fun u hu => (hQprops t ht u hu).2.1)
      (fun u hu => (hQprops t ht u hu).2.2.1) (fun u hu => (hQprops t ht u hu).2.2.2)
  -- Helper: finish when M u = a • (1 - vecMulVec u u) (m = 0)
  have finish_m0 : ∀ a : ℝ, (∀ u, ∑ i, u i * u i = 1 → M u = a • (1 - Matrix.vecMulVec u u)) →
      ∃ (m : ℕ) (a' : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ),
        (∀ s, (J s).transpose = -J s) ∧
        (∀ s, J s * J s = -1) ∧
        (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
        ∀ i j k l, R i j k l =
          a' * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
    intro a ha
    refine clifford_of_bilinear hH1 (by omega) h1 h3 (m := 0) (a := a) (c := Fin.elim0)
      (B := Fin.elim0) (fun s => s.elim0) (fun s => s.elim0) (fun s => s.elim0)
      (fun s => s.elim0) (fun s => s.elim0) (fun s => s.elim0) (fun s => s.elim0)
      (fun s => s.elim0) (fun u hu => ?_)
    simpa using ha u hu
  -- Helper: finish when M u = a • (1 - vecMulVec u u) + δ • F u with δ ≠ 0 and F rank-1 tangent proj
  have finish_m1 : ∀ (a δ : ℝ) (F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ), δ ≠ 0 →
      (∀ u, ∑ i, u i * u i = 1 → (F u).transpose = F u) →
      (∀ u, ∑ i, u i * u i = 1 → F u * F u = F u) →
      (∀ u, ∑ i, u i * u i = 1 → (F u).mulVec u = 0) →
      (∀ u, ∑ i, u i * u i = 1 → (F u).trace = 1) →
      (∀ u, ∑ i, u i * u i = 1 → M u = a • (1 - Matrix.vecMulVec u u) + δ • F u) →
      ∃ (m : ℕ) (a' : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ),
        (∀ s, (J s).transpose = -J s) ∧
        (∀ s, J s * J s = -1) ∧
        (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
        ∀ i j k l, R i j k l =
          a' * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
    intro a δ F hδ f1 f2 f3 f4 fM
    let BP : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun x y =>
      δ⁻¹ • ((Matrix.of fun l i => (1 / 2 : ℝ) * ∑ j, ∑ k, (x j * y k + y j * x k) * R i j k l) -
        a • ((∑ j, x j * y j) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          (1 / 2 : ℝ) • (Matrix.vecMulVec x y + Matrix.vecMulVec y x)))
    have bp := bilProj_props R δ a (BP := BP) (fun _ _ => rfl)
    have hBF : ∀ u, ∑ i, u i * u i = 1 → BP u u = F u := by
      intro u hu
      rw [bp.2.2.2 u hu]
      change δ⁻¹ • (M u - a • (1 - Matrix.vecMulVec u u)) = F u
      rw [fM u hu, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ, one_smul]
    refine clifford_of_bilinear hH1 (by omega) h1 h3 (m := 1) (a := a) (c := fun _ => δ / 3)
      (B := fun _ => BP)
      (fun _ => bp.1) (fun _ => bp.2.1) (fun _ => bp.2.2.1)
      (fun _ u hu => by rw [hBF u hu]; exact f1 u hu)
      (fun _ u hu => by rw [hBF u hu]; exact f2 u hu)
      (fun _ u hu => by rw [hBF u hu]; exact f3 u hu)
      (fun _ u hu => by rw [hBF u hu]; exact f4 u hu)
      (fun s t _ hst => absurd (Subsingleton.elim s t) hst)
      (fun u hu => ?_)
    rw [Fin.sum_univ_one, hBF u hu]
    have h3d : (3 : ℝ) * (δ / 3) = δ := by ring
    rw [h3d]
    exact fM u hu
  -- Case analysis on whether Snz has a large-multiplicity eigenvalue (>= n - 2)
  by_cases hbig : ∃ t ∈ Snz, n - 2 ≤ P.roots.count t
  · obtain ⟨t, ht, htc⟩ := hbig
    have ht0 : t ≠ 0 := (Finset.mem_erase.1 ht).1
    have htle : P.roots.count t ≤ n - 1 :=
      le_trans (Finset.single_le_sum (f := fun x => P.roots.count x)
        (fun x _ => Nat.zero_le _) ht) hsum_le
    by_cases hfull : P.roots.count t = n - 1
    · -- All remaining roots are 0, so Snz = {t} and Q t u = 1 - vecMulVec u u
      have hSnz_eq : Snz = {t} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hxt
          have hpair : ({t, x} : Finset ℝ) ⊆ Snz := by
            intro y hy
            rcases Finset.mem_insert.1 hy with rfl | hy'
            · exact ht
            · rw [Finset.mem_singleton.1 hy']; exact hx
          have hsum2 := le_trans (Finset.sum_le_sum_of_subset (f := fun y => P.roots.count y)
            hpair) hsum_le
          rw [Finset.sum_pair (Ne.symm hxt), hfull] at hsum2
          have hx1 : 1 ≤ P.roots.count x :=
            Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 (Finset.mem_of_mem_erase hx))
          omega
        · rintro rfl; exact ht
      refine finish_m0 t (fun u hu => ?_)
      rw [hMsum u hu, hSnz_eq, Finset.sum_singleton]
      have qp := hQprops t ht u hu
      have cp := compl hu qp.1 qp.2.1 qp.2.2.1
      have htr0 : (1 - Matrix.vecMulVec u u - Q t u).trace = 0 := by
        rw [cp.2.2.2, qp.2.2.2, hfull, Nat.cast_sub (by omega)]
        push_cast; ring
      have hE0 := eq_zero_of_proj_trace_zero cp.1 cp.2.1 htr0
      rw [sub_eq_zero.1 hE0]
    · -- P.roots.count t = n - 2
      have ht_n2 : P.roots.count t = n - 2 := by omega
      by_cases hother : ∃ b ∈ Snz, b ≠ t
      · obtain ⟨b, hb, hbt⟩ := hother
        have hb1_le : 1 ≤ P.roots.count b :=
          Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 (Finset.mem_of_mem_erase hb))
        have hSnz_eq : Snz = {t, b} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hnot
            push Not at hnot
            have h3sub : ({t, b, x} : Finset ℝ) ⊆ Snz := by
              intro y hy
              rcases Finset.mem_insert.1 hy with rfl | hy1
              · exact ht
              · rcases Finset.mem_insert.1 hy1 with rfl | hy2
                · exact hb
                · rw [Finset.mem_singleton.1 hy2]; exact hx
            have hsum3 := le_trans (Finset.sum_le_sum_of_subset (f := fun y => P.roots.count y)
              h3sub) hsum_le
            have htb : t ∉ ({b, x} : Finset ℝ) := by
              simp [Ne.symm hbt, Ne.symm hnot.1]
            rw [Finset.sum_insert htb, Finset.sum_pair (Ne.symm hnot.2), ht_n2] at hsum3
            have hx1 : 1 ≤ P.roots.count x :=
              Multiset.one_le_count_iff_mem.2
                (Multiset.mem_toFinset.1 (Finset.mem_of_mem_erase hx))
            omega
          · rintro (rfl | rfl)
            · exact ht
            · exact hb
        have hb_eq1 : P.roots.count b = 1 := by
          have h2 := hsum_le
          rw [hSnz_eq, Finset.sum_pair (Ne.symm hbt), ht_n2] at h2
          omega
        refine finish_m1 t (b - t) (Q b) (sub_ne_zero.2 hbt)
          (fun u hu => (hQprops b hb u hu).1)
          (fun u hu => (hQprops b hb u hu).2.1)
          (fun u hu => (hQprops b hb u hu).2.2.1)
          (fun u hu => by rw [(hQprops b hb u hu).2.2.2, hb_eq1]; norm_num)
          (fun u hu => ?_)
        rw [hMsum u hu, hSnz_eq, Finset.sum_pair (Ne.symm hbt)]
        have qt := hQprops t ht u hu
        have qb := hQprops b hb u hu
        have qtb := hQorth t ht b hb (Ne.symm hbt) u hu
        have qbt := hQorth b hb t ht hbt u hu
        have hsum_t : (Q t u + Q b u).transpose = Q t u + Q b u := by
          rw [Matrix.transpose_add, qt.1, qb.1]
        have hsum_p : (Q t u + Q b u) * (Q t u + Q b u) = Q t u + Q b u := by
          simp only [Matrix.add_mul, Matrix.mul_add, qt.2.1, qb.2.1, qtb, qbt, add_zero, zero_add]
        have hsum_u : (Q t u + Q b u).mulVec u = 0 := by
          rw [Matrix.add_mulVec, qt.2.2.1, qb.2.2.1, add_zero]
        have cp := compl hu hsum_t hsum_p hsum_u
        have htr0 : (1 - Matrix.vecMulVec u u - (Q t u + Q b u)).trace = 0 := by
          rw [cp.2.2.2, Matrix.trace_add, qt.2.2.2, qb.2.2.2, ht_n2, hb_eq1,
            Nat.cast_sub (by omega)]
          push_cast; ring
        have hQt_eq : Q t u = 1 - Matrix.vecMulVec u u - Q b u := by
          have := sub_eq_zero.1 (eq_zero_of_proj_trace_zero cp.1 cp.2.1 htr0)
          exact eq_sub_of_add_eq (this.symm)
        rw [hQt_eq, smul_sub, sub_smul]
        abel
      · -- Snz = {t} with count t = n - 2
        push Not at hother
        have hSnz_eq : Snz = {t} := by
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => hother x hx, fun h => h ▸ ht⟩
        let F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
          fun u => 1 - Matrix.vecMulVec u u - Q t u
        refine finish_m1 t (-t) F (neg_ne_zero.2 ht0)
          (fun u hu => (compl hu (hQprops t ht u hu).1 (hQprops t ht u hu).2.1
            (hQprops t ht u hu).2.2.1).1)
          (fun u hu => (compl hu (hQprops t ht u hu).1 (hQprops t ht u hu).2.1
            (hQprops t ht u hu).2.2.1).2.1)
          (fun u hu => (compl hu (hQprops t ht u hu).1 (hQprops t ht u hu).2.1
            (hQprops t ht u hu).2.2.1).2.2.1)
          (fun u hu => by
            rw [(compl hu (hQprops t ht u hu).1 (hQprops t ht u hu).2.1
              (hQprops t ht u hu).2.2.1).2.2.2, (hQprops t ht u hu).2.2.2, ht_n2,
              Nat.cast_sub (by omega)]
            push_cast; ring)
          (fun u hu => ?_)
        rw [hMsum u hu, hSnz_eq, Finset.sum_singleton]
        dsimp only [F]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
  · -- Every t ∈ Snz has P.roots.count t = 1
    push Not at hbig
    have hall1 : ∀ t ∈ Snz, P.roots.count t = 1 := fun t ht =>
      (hcount_dich t ht).resolve_right (not_le.2 (hbig t ht))
    by_cases hemp : Snz = ∅
    · refine finish_m0 0 (fun u hu => ?_)
      rw [hMsum u hu, hemp, Finset.sum_empty, zero_smul]
    · obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      have ht0 : t ≠ 0 := (Finset.mem_erase.1 ht).1
      -- No second element in Snz, else Q t + Q b has rank 2
      have hSnz_eq : Snz = {t} := by
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx => ?_, fun h => h ▸ ht⟩
        by_contra hxt
        exfalso
        refine no_mid_rank 2 (by omega) (by omega) (fun u => Q t u + Q x u)
          ((hQc t).add (hQc x))
          (fun u hu => by rw [Matrix.transpose_add, (hQprops t ht u hu).1, (hQprops x hx u hu).1])
          (fun u hu => by
            simp only [Matrix.add_mul, Matrix.mul_add, (hQprops t ht u hu).2.1,
              (hQprops x hx u hu).2.1, hQorth t ht x hx (Ne.symm hxt) u hu,
              hQorth x hx t ht hxt u hu, add_zero, zero_add])
          (fun u hu => by
            rw [Matrix.add_mulVec, (hQprops t ht u hu).2.2.1, (hQprops x hx u hu).2.2.1, add_zero])
          (fun u hu => by
            rw [Matrix.trace_add, (hQprops t ht u hu).2.2.2, (hQprops x hx u hu).2.2.2,
              hall1 t ht, hall1 x hx]
            norm_num)
      refine finish_m1 0 t (Q t) ht0
        (fun u hu => (hQprops t ht u hu).1)
        (fun u hu => (hQprops t ht u hu).2.1)
        (fun u hu => (hQprops t ht u hu).2.2.1)
        (fun u hu => by rw [(hQprops t ht u hu).2.2.2, hall1 t ht]; norm_num)
        (fun u hu => ?_)
      rw [hMsum u hu, hSnz_eq, Finset.sum_singleton, zero_smul, zero_add]

end SpectralCollapse

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3 hH4 n hn he hn16 R P h1 h2 h3 hP
  rcases he with ⟨k, hk⟩
  by_cases hmod : n % 4 = 2
  · exact case_mod4_eq_2 hH1 hH2 hn hmod R P h1 h2 h3 hP
  · by_cases h8 : n = 8
    · subst h8
      obtain ⟨m, a, c, B, b1, b2, b3, b4, b5, b6, b7, b8, hM⟩ := hH3 R P h1 h2 h3 hP
      exact clifford_of_bilinear hH1 (by omega) h1 h3 b1 b2 b3 b4 b5 b6 b7 b8 hM
    · have h12 : 12 ≤ n := by omega
      have hdiv4 : n % 4 = 0 := by omega
      obtain ⟨m, a, c, B, b1, b2, b3, b4, b5, b6, b7, b8, hM⟩ :=
        hH4 n h12 hdiv4 hn16 R P h1 h2 h3 hP
      exact clifford_of_bilinear hH1 (by omega) h1 h3 b1 b2 b3 b4 b5 b6 b7 b8 hM

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1
