import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1
import Mathlib

/-
Dimension 16, at least three distinct Jacobi eigenvalues on the orthogonal complement of the unit
vector, one of them of multiplicity 7 or 8.

Proved here:
* the spectral data at each unit vector and the multiplicity count: outside the big eigenvalue all the
  multiplicities are at most 6, or the pattern is 7, 1, 7;
* the peeling induction: one quadratic eigenprojection in each spectral type gives all of them;
* the assembly: the complex structures of different eigenvalues anticommute, and the curvature
  tensor is the combination of all of them.

Remaining hypotheses:
* H1: a quadratic eigenprojection for three eigenvalues without a simple one, or at least four.
* H2: projections of rank at most 6 (known theorem).
* H3: the pattern 7, 1, 7.
* H4: a quadratic eigenprojection for three eigenvalues with a simple one.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators

/-- Three tangent eigenvalues without a simple one, or at least four tangent eigenvalues: some
eigenprojection of the Jacobi operator is the Jacobi operator of a curvature tensor (it is quadratic). -/
def H1 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ t ∈ σ, 1 ≤ m t) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    ((σ.card = 3 ∧ ∀ t ∈ σ, 2 ≤ m t) ∨ 4 ≤ σ.card) →
    ∃ t ∈ σ, ∃ S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = E t u

/-- Known theorem (Chi, Nikolayevsky). If the Jacobi operators at the unit vectors are projections of
rank m at most 6, the curvature tensor is built from m anticommuting complex structures. -/
def H2 : Prop :=
  ∀ (m : ℕ) (S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ), m ≤ 6 →
    ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = m) →
    ∃ J : Fin m → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, S i j k l = 1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))

/-- Multiplicities 7, 1, 7. The Jacobi operators are projections of rank 7 and they kill K u for one
complex structure K. Then the eigenspace of rank 7 or the complementary one of rank 7 is spanned by
seven anticommuting complex structures that also anticommute with K. -/
def H3 : Prop :=
  ∀ (S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (K : Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) →
    K.transpose = -K → K * K = -1 →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = 7 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec (K.mulVec u) = 0) →
    ∃ J : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      (∀ s, J s * K = -(K * J s)) ∧
      ((∀ i j k l, S i j k l = 1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) ∨
        ∀ i j k l, S i j k l = ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) -
          1 / 3 * (K i l * K j k - K j l * K i k - 2 * (K i j * K k l)) -
          1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))

/-- Three tangent eigenvalues, one of them is simple: its eigenprojection is quadratic. -/
def H4 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ t ∈ σ, 1 ≤ m t) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    σ.card = 3 → ∀ t ∈ σ, m t = 1 →
    ∃ S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = E t u

section Engine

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

end Engine

section Tools

variable {n : ℕ} {Jac : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  {KT : Fin n → Fin n → Fin n → Fin n → ℝ}

lemma jac_symm (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    {S : Fin n → Fin n → Fin n → Fin n → ℝ} (h : ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0))) (u : Fin n → ℝ) :
    (Jac S u).transpose = Jac S u := by
  have ps := pair_symm h.1 h.2.1 h.2.2
  ext l i
  simp only [hJ, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [ps l k j i, h.1 j i l k, h.2.1 i j l k]; ring

lemma jac_self (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    {S : Fin n → Fin n → Fin n → Fin n → ℝ} (h : ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0))) (u : Fin n → ℝ) :
    (Jac S u).mulVec u = 0 := by
  funext l
  simp only [hJ, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  have e : ∑ i, (∑ j, ∑ k, u j * u k * S i j k l) * u i =
      ∑ i, ∑ j, ∑ k, u i * u j * u k * S i j k l := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have e' : ∑ i, ∑ j, ∑ k, u i * u j * u k * S i j k l =
      -∑ i, ∑ j, ∑ k, u i * u j * u k * S i j k l := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [h.1 j i k l]; ring
  rw [e]; linarith

lemma kt_form (hK : ∀ i j k l, KT i j k l = (if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0))
    (i j k l : Fin n) : KT i j k l =
    (1 : ℝ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
    ∑ s : Fin 0, (Fin.elim0 s : ℝ) * ((Fin.elim0 s : Matrix (Fin n) (Fin n) ℝ) i l *
      (Fin.elim0 s : Matrix (Fin n) (Fin n) ℝ) j k -
      (Fin.elim0 s : Matrix (Fin n) (Fin n) ℝ) j l * (Fin.elim0 s : Matrix (Fin n) (Fin n) ℝ) i k -
      2 * ((Fin.elim0 s : Matrix (Fin n) (Fin n) ℝ) i j *
        (Fin.elim0 s : Matrix (Fin n) (Fin n) ℝ) k l)) := by
  simp [hK]

lemma kt_curv (hK : ∀ i j k l, KT i j k l = (if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0))
    : ((∀ i j k l, KT i j k l = -KT j i k l) ∧
      (∀ i j k l, KT i j k l = -KT i j l k) ∧
      (∀ i j k l, KT i j k l + KT j k i l + KT k i j l = 0)) := by
  refine ⟨fun i j k l => by simp only [hK]; ring, fun i j k l => by simp only [hK]; ring,
    fun i j k l => ?_⟩
  exact cliffTensor_bianchi (m := 0) 1 (fun s => Fin.elim0 s) (fun s => Fin.elim0 s) (kt_form hK)
    (fun s => s.elim0) i j k l

lemma kt_jac (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    (hK : ∀ i j k l, KT i j k l = (if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0))
    {u : Fin n → ℝ} (hu : ∑ i, u i * u i = 1) :
    Jac KT u = 1 - Matrix.vecMulVec u u := by
  ext l i
  have h := cliffTensor_jacobi (m := 0) 1 (fun s => Fin.elim0 s) (fun s => Fin.elim0 s) (kt_form hK)
    (fun s => s.elim0) hu l i
  simp only [hJ, Matrix.of_apply]
  rw [h]
  simp

lemma jac_comb (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    (S T : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : ℝ) (u : Fin n → ℝ) :
    Jac (fun i j k l => a * (S i j k l - b * T i j k l)) u = a • (Jac S u - b • Jac T u) := by
  ext l i
  simp only [hJ, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma curv_comb {S T : Fin n → Fin n → Fin n → Fin n → ℝ} (hS : ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0))) (hT : ((∀ i j k l, T i j k l = -T j i k l) ∧
      (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0)))
    (a b : ℝ) {X : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hX : ∀ i j k l, X i j k l = a * (S i j k l - b * T i j k l)) : ((∀ i j k l, X i j k l = -X j i k l) ∧
      (∀ i j k l, X i j k l = -X i j l k) ∧
      (∀ i j k l, X i j k l + X j k i l + X k i j l = 0)) := by
  refine ⟨fun i j k l => ?_, fun i j k l => ?_, fun i j k l => ?_⟩
  · rw [hX, hX, hS.1 i j k l, hT.1 i j k l]; ring
  · rw [hX, hX, hS.2.1 i j k l, hT.2.1 i j k l]; ring
  · rw [hX, hX, hX]
    linear_combination a * hS.2.2 i j k l - a * b * hT.2.2 i j k l

lemma mul_tan {A : Matrix (Fin n) (Fin n) ℝ} {u : Fin n → ℝ} (h : A.mulVec u = 0) :
    A * (1 - Matrix.vecMulVec u u) = A := by
  have a1 : A * Matrix.vecMulVec u u = 0 := by
    rw [Matrix.mul_vecMulVec, h]
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [Matrix.mul_sub, a1, Matrix.mul_one, sub_zero]

/-- A finite family of pairwise orthogonal symmetric projections that kill u adds up to a symmetric
projection that kills u. -/
lemma sum_proj {ι : Type*} [DecidableEq ι] (T : Finset ι) (F : ι → Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ)
    (f1 : ∀ t ∈ T, (F t).transpose = F t) (f2 : ∀ t ∈ T, F t * F t = F t)
    (f3 : ∀ t ∈ T, (F t).mulVec u = 0) (f4 : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → F s * F t = 0) :
    (∑ t ∈ T, F t).transpose = ∑ t ∈ T, F t ∧
    (∑ t ∈ T, F t) * (∑ t ∈ T, F t) = ∑ t ∈ T, F t ∧
    (∑ t ∈ T, F t).mulVec u = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl f1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem s hs
      (fun t ht hts => f4 s hs t ht (Ne.symm hts)), f2 s hs]
  · rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero f3

/-- Tangent spectral theorem at a unit vector u. -/
lemma tan_spec {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) {u : Fin n → ℝ}
    (hu : ∑ i, u i * u i = 1) (hAu : A.mulVec u = 0) :
    ∃ E : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t ∈ (A.charpoly.roots.erase 0).toFinset, E t * E t = E t ∧
        (E t).trace = ((A.charpoly.roots.erase 0).count t : ℝ) ∧ A * E t = t • E t) ∧
      ∑ t ∈ (A.charpoly.roots.erase 0).toFinset, E t = 1 - Matrix.vecMulVec u u := by
  obtain ⟨hcard, hQ, hO, hS⟩ := spec_decomp hA
  have h0 : (0 : ℝ) ∈ A.charpoly.roots := zero_mem_roots hA hu hAu
  set ρ := A.charpoly.roots with hρ
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ → Matrix (Fin n) (Fin n) ℝ,
      ∀ t, Q t = Polynomial.aeval A (Lagrange.basis ρ.toFinset id t) := ⟨_, fun _ => rfl⟩
  simp only [← hQdef] at hQ hO hS
  have hT : (ρ.erase 0).toFinset.erase 0 = ρ.toFinset.erase 0 := by
    ext t
    simp only [Finset.mem_erase, Multiset.mem_toFinset]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, Multiset.mem_of_mem_erase b⟩
    · rintro ⟨a, b⟩; exact ⟨a, (Multiset.mem_erase_of_ne a).2 b⟩
  have hQu : ∀ t ∈ ρ.toFinset.erase 0, (Q t).mulVec u = 0 := by
    intro t ht
    have h := congrArg (fun M => Matrix.mulVec M u) (hQ t (Finset.mem_of_mem_erase ht)).2.2.2.1
    simp only [← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_zero, Matrix.smul_mulVec] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (Finset.ne_of_mem_erase ht)
  have hW := sum_proj (ρ.toFinset.erase 0) Q u
    (fun t ht => (hQ t (Finset.mem_of_mem_erase ht)).1)
    (fun t ht => (hQ t (Finset.mem_of_mem_erase ht)).2.1) hQu
    (fun s hs t ht hst => hO s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst)
  have hC := compl hu hW.1 hW.2.1 hW.2.2
  set W := ∑ t ∈ ρ.toFinset.erase 0, Q t with hWdef
  have hcnt : (∑ t ∈ ρ.toFinset.erase 0, (ρ.count t : ℝ)) + (ρ.count 0 : ℝ) = n := by
    have h := Multiset.toFinset_sum_count_eq ρ
    rw [hcard, ← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.2 h0)] at h
    rw [add_comm]
    exact_mod_cast h
  have htr : (1 - Matrix.vecMulVec u u - W).trace = ((ρ.erase 0).count 0 : ℝ) := by
    have h1 : 1 ≤ ρ.count 0 := Multiset.one_le_count_iff_mem.2 h0
    have hWt : W.trace = ∑ t ∈ ρ.toFinset.erase 0, (ρ.count t : ℝ) := by
      rw [hWdef, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun t ht => (hQ t (Finset.mem_of_mem_erase ht)).2.2.2.2
    rw [hC.2.2.2, hWt, Multiset.count_erase_self, Nat.cast_sub h1]
    push_cast
    linarith
  have hAW : A * (1 - Matrix.vecMulVec u u - W) = 0 := by
    rw [Matrix.mul_sub, mul_tan hAu, hWdef, Finset.mul_sum]
    conv_lhs => lhs; rw [hS]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun t ht => (hQ t (Finset.mem_of_mem_erase ht)).2.2.1.symm
  refine ⟨fun t => if t = 0 then 1 - Matrix.vecMulVec u u - W else Q t, fun t ht => ?_, ?_⟩
  · by_cases ht0 : t = 0
    · subst ht0
      simp only [if_true]
      exact ⟨hC.2.1, htr, by rw [hAW, zero_smul]⟩
    · simp only [if_neg ht0]
      have h := hQ t (Multiset.mem_toFinset.2
        (Multiset.mem_of_mem_erase (Multiset.mem_toFinset.1 ht)))
      exact ⟨h.2.1, by rw [h.2.2.2.2, Multiset.count_erase_of_ne ht0], h.2.2.1⟩
  · have hrest : ∑ t ∈ (ρ.erase 0).toFinset.erase 0,
        (if t = 0 then 1 - Matrix.vecMulVec u u - W else Q t) = W := by
      rw [hT, hWdef]
      exact Finset.sum_congr rfl fun t ht => if_neg (Finset.ne_of_mem_erase ht)
    by_cases h : (0 : ℝ) ∈ (ρ.erase 0).toFinset
    · rw [← Finset.add_sum_erase _ _ h, hrest]
      simp
    · rw [Finset.erase_eq_of_notMem h] at hrest
      rw [hrest]
      have hz : (ρ.erase 0).count 0 = 0 :=
        Multiset.count_eq_zero.2 fun h' => h (Multiset.mem_toFinset.2 h')
      rw [hz, Nat.cast_zero] at htr
      exact (sub_eq_zero.1 (eq_zero_of_proj_trace_zero hC.1 hC.2.1 htr)).symm


end Tools

section Tools16

variable {Jac : (Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
  {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}

lemma exists_kt : ∃ KT : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ i j k l, KT i j k l =
      (if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0) := ⟨_, fun _ _ _ _ => rfl⟩

/-- At most two tangent eigenvalues. -/
lemma two (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (hR : ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)))
    (hD : (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        Jac R u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)) (hc : σ.card ≤ 2) (t : ℝ) (ht : t ∈ σ) : ∃ S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac S u = E t u := by
  obtain ⟨KT, hK⟩ := exists_kt
  have hc' : (σ.erase t).card ≤ 1 := by
    rw [Finset.card_erase_of_mem ht]; omega
  rcases Finset.card_le_one_iff_subset_singleton.1 hc' with ⟨s, hs⟩
  rcases Finset.subset_singleton_iff.1 hs with h0 | h1
  · refine ⟨KT, (kt_curv hK), fun u hu => ?_⟩
    obtain ⟨_, _, hE⟩ := hD u hu
    rw [← Finset.add_sum_erase _ _ ht, h0, Finset.sum_empty, add_zero] at hE
    rw [kt_jac hJ hK hu, hE]
  · have hsT : s ∈ σ.erase t := by rw [h1]; simp
    have hst : t - s ≠ 0 := sub_ne_zero.2 (Ne.symm (Finset.ne_of_mem_erase hsT))
    refine ⟨_, curv_comb hR (kt_curv hK) (t - s)⁻¹ s (fun _ _ _ _ => rfl), fun u hu => ?_⟩
    obtain ⟨hM, _, hE⟩ := hD u hu
    rw [← Finset.add_sum_erase _ _ ht, h1, Finset.sum_singleton] at hE
    have hM' : Jac R u = t • E t u + s • E s u := by
      rw [← (hM t ht).2.2.2, ← (hM s (Finset.mem_of_mem_erase hsT)).2.2.2, ← Matrix.mul_add, hE,
        mul_tan (jac_self hJ hR u)]
    rw [jac_comb hJ, kt_jac hJ hK hu, ← hE, hM']
    have : t • E t u + s • E s u - s • (E t u + E s u) = (t - s) • E t u := by
      rw [smul_add, sub_smul]; abel
    rw [this, smul_smul, inv_mul_cancel₀ hst, one_smul]

/-- Peeling: a quadratic eigenprojection E t0 is moved to the eigenvalue d. -/
lemma peel (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    {R S X : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {t0 d : ℝ} (h0 : t0 ∈ σ) (hd : d ∈ σ) (hd0 : d ≠ t0)
    (hS : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac S u = E t0 u)
    (hX : X = fun i j k l => 1 * (R i j k l - (t0 - d) * S i j k l))
    (hD : (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        Jac R u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)) :
    ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ.erase t0, (if t = d then E d u + E t0 u else E t u).transpose =
          (if t = d then E d u + E t0 u else E t u) ∧
        (if t = d then E d u + E t0 u else E t u) * (if t = d then E d u + E t0 u else E t u) =
          (if t = d then E d u + E t0 u else E t u) ∧
        (if t = d then E d u + E t0 u else E t u).trace =
          (((if t = d then m d + m t0 else m t) : ℕ) : ℝ) ∧
        Jac X u * (if t = d then E d u + E t0 u else E t u) =
          t • (if t = d then E d u + E t0 u else E t u)) ∧
      (∀ s ∈ σ.erase t0, ∀ t ∈ σ.erase t0, s ≠ t →
        (if s = d then E d u + E t0 u else E s u) * (if t = d then E d u + E t0 u else E t u) = 0) ∧
      ∑ t ∈ σ.erase t0, (if t = d then E d u + E t0 u else E t u) = 1 - Matrix.vecMulVec u u := by
  intro u hu
  obtain ⟨a, b, c⟩ := hD u hu
  have hJX : Jac X u = Jac R u - (t0 - d) • E t0 u := by
    rw [hX, jac_comb hJ, one_smul, hS u hu]
  have od := b d hd t0 h0 hd0
  have do' := b t0 h0 d hd hd0.symm
  have hdm : d ∈ σ.erase t0 := Finset.mem_erase.2 ⟨hd0, hd⟩
  refine ⟨fun t ht => ?_, fun s hs t ht hst => ?_, ?_⟩
  · have ht' := Finset.mem_of_mem_erase ht
    have htn := Finset.ne_of_mem_erase ht
    by_cases h : t = d
    · subst h
      simp only [if_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.transpose_add, (a t hd).1, (a t0 h0).1]
      · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, (a t hd).2.1, (a t0 h0).2.1, od, do']
        abel
      · rw [Matrix.trace_add, (a t hd).2.2.1, (a t0 h0).2.2.1]; push_cast; rfl
      · rw [hJX, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, (a t hd).2.2.2, (a t0 h0).2.2.2,
          Matrix.smul_mul, Matrix.smul_mul, do', (a t0 h0).2.1]
        module
    · simp only [if_neg h]
      refine ⟨(a t ht').1, (a t ht').2.1, (a t ht').2.2.1, ?_⟩
      rw [hJX, Matrix.sub_mul, (a t ht').2.2.2, Matrix.smul_mul, b t0 h0 t ht' (Ne.symm htn),
        smul_zero, sub_zero]
  · have ht' := Finset.mem_of_mem_erase ht
    have htn := Finset.ne_of_mem_erase ht
    have hs' := Finset.mem_of_mem_erase hs
    have hsn := Finset.ne_of_mem_erase hs
    by_cases h1 : s = d
    · subst h1
      rw [if_pos rfl, if_neg (Ne.symm hst), Matrix.add_mul, b s hs' t ht' hst,
        b t0 h0 t ht' (Ne.symm htn), add_zero]
    · by_cases h2 : t = d
      · subst h2
        rw [if_pos rfl, if_neg hst, Matrix.mul_add, b s hs' t ht' hst, b s hs' t0 h0 hsn, add_zero]
      · rw [if_neg h1, if_neg h2]; exact b s hs' t ht' hst
  · rw [← c, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hdm,
      ← Finset.add_sum_erase _ _ hdm, if_pos rfl]
    have : ∑ t ∈ (σ.erase t0).erase d, (if t = d then E d u + E t0 u else E t u) =
        ∑ t ∈ (σ.erase t0).erase d, E t u :=
      Finset.sum_congr rfl fun t ht => if_neg (Finset.ne_of_mem_erase ht)
    rw [this]; abel

/-- One quadratic eigenprojection for each spectral type with at least three eigenvalues gives all
the eigenprojections. -/
lemma induct (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    (hone : ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ), ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) → (∀ t ∈ σ, 1 ≤ m t) → (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        Jac R u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) → 3 ≤ σ.card → ∃ t ∈ σ, ∃ S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac S u = E t u) :
    ∀ (N : ℕ), ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ), σ.card = N → ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) → (∀ t ∈ σ, 1 ≤ m t) → (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        Jac R u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) → ∀ t ∈ σ, ∃ S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac S u = E t u := by
  intro N
  induction N with
  | zero =>
    intro R σ m E hN _ _ _ t ht
    rw [Finset.card_eq_zero.1 hN] at ht
    simp at ht
  | succ N ih =>
    intro R σ m E hN hR hm hD t ht
    by_cases hc : σ.card ≤ 2
    · exact two hJ hR hD hc t ht
    obtain ⟨t0, h0, S, hS, hSE⟩ := hone R σ m E hR hm hD (by omega)
    by_cases htt : t = t0
    · subst htt; exact ⟨S, hS, hSE⟩
    have hex : ((σ.erase t0).erase t).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨htt, ht⟩),
        Finset.card_erase_of_mem h0]
      omega
    obtain ⟨d, hd⟩ := hex
    have hdt : d ≠ t := Finset.ne_of_mem_erase hd
    have hd1 := Finset.mem_of_mem_erase hd
    have hd0 : d ≠ t0 := Finset.ne_of_mem_erase hd1
    have hds := Finset.mem_of_mem_erase hd1
    obtain ⟨S', hS', hSE'⟩ := ih (fun i j k l => 1 * (R i j k l - (t0 - d) * S i j k l)) (σ.erase t0)
      (fun t => if t = d then m d + m t0 else m t)
      (fun t u => if t = d then E d u + E t0 u else E t u)
      (by rw [Finset.card_erase_of_mem h0]; omega)
      (curv_comb hR hS 1 (t0 - d) (fun _ _ _ _ => rfl))
      (fun s hs => by
        have := hm d hds
        have := hm s (Finset.mem_of_mem_erase hs)
        split_ifs <;> omega)
      (peel hJ h0 hds hd0 hSE rfl hD) t (Finset.mem_erase.2 ⟨htt, ht⟩)
    refine ⟨S', hS', fun u hu => ?_⟩
    rw [hSE' u hu]
    exact if_neg (Ne.symm hdt)

lemma tangent_symm (u : Fin 16 → ℝ) :
    (1 - Matrix.vecMulVec u u : Matrix (Fin 16) (Fin 16) ℝ).transpose = 1 - Matrix.vecMulVec u u := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.one_apply, mul_comm, eq_comm]

/-- Symmetry and orthogonality of tangent eigenprojections. -/
lemma spec_extra {A : Matrix (Fin 16) (Fin 16) ℝ} (hA : A.transpose = A) {u : Fin 16 → ℝ}
    (hu : ∑ i, u i * u i = 1) (hAu : A.mulVec u = 0) (F : ℝ → Matrix (Fin 16) (Fin 16) ℝ)
    (h1 : ∀ t ∈ σ, A * F t = t • F t) (h2 : ∑ t ∈ σ, F t = 1 - Matrix.vecMulVec u u) :
    (∀ t ∈ σ, (F t).transpose = F t) ∧ ∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → F s * F t = 0 := by
  set T := (1 - Matrix.vecMulVec u u : Matrix (Fin 16) (Fin 16) ℝ) with hT
  have hTs : T.transpose = T := tangent_symm u
  have hAT : A * T = A := mul_tan hAu
  have hTA : T * A = A := by
    have := congrArg Matrix.transpose hAT
    rwa [Matrix.transpose_mul, hTs, hA] at this
  have hcomm : Commute A T := by rw [Commute, SemiconjBy, hAT, hTA]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Polynomial ℝ, ∀ t, g t = Lagrange.basis σ id t := ⟨_, fun _ => rfl⟩
  have hpow : ∀ s ∈ σ, ∀ q : Polynomial ℝ, Polynomial.aeval A q * F s = q.eval s • F s := by
    intro s hs q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.add_mul, hp, hq, Polynomial.eval_add, add_smul]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.smul_mul, mul_smul]
      congr 1
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, h1 s hs, smul_smul, pow_succ]
  have hev : ∀ s ∈ σ, ∀ t ∈ σ, Polynomial.aeval A (g t) * F s = if s = t then F s else 0 := by
    intro s hs t ht
    rw [hpow s hs, hg]
    split_ifs with h
    · subst h
      rw [show (Lagrange.basis σ id s).eval s = 1 from
        Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hs, one_smul]
    · rw [show (Lagrange.basis σ id t).eval s = 0 from
        Lagrange.eval_basis_of_ne (v := id) (Ne.symm h) hs, zero_smul]
  have hF : ∀ t ∈ σ, Polynomial.aeval A (g t) * T = F t := by
    intro t ht
    rw [← h2, Finset.mul_sum, Finset.sum_congr rfl fun s hs => hev s hs t ht,
      Finset.sum_ite_eq' σ t, if_pos ht]
  have hGs : ∀ q : Polynomial ℝ, (Polynomial.aeval A q).transpose = Polynomial.aeval A q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.transpose_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.transpose_smul, Matrix.transpose_pow, hA]
  have hGT : ∀ q : Polynomial ℝ, T * Polynomial.aeval A q = Polynomial.aeval A q * T := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      exact ((hcomm.pow_left n).eq).symm
  have hTT : T * T = T := by
    have huu : dotProduct u u = 1 := hu
    have : Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
      rw [Matrix.vecMulVec_mul_vecMulVec, huu, one_smul]
    rw [hT, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, this]; simp
  refine ⟨fun t ht => ?_, fun s hs t ht hst => ?_⟩
  · rw [← hF t ht, Matrix.transpose_mul, hTs, hGs, hGT]
  · have hTF : T * F t = F t := by
      conv_lhs => rw [← hF t ht]
      rw [← Matrix.mul_assoc, hGT, Matrix.mul_assoc, hTT, hF t ht]
    rw [← hF s hs, Matrix.mul_assoc, hTF, hev t ht s hs, if_neg (Ne.symm hst)]

end Tools16


section Extra

variable {Jac : (Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}

open Matrix

/-- The Jacobi operator of a combination of a finite family of complex structures. -/
lemma jac_fam (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) {ι : Type} [Fintype ι]
    (a : ℝ) (c : ι → ℝ) (J : ι → Matrix (Fin 16) (Fin 16) ℝ) (hs : ∀ s, (J s).transpose = -J s)
    {S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (hS : ∀ i j k l, S i j k l = a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) + ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) :
    Jac S u = a • (1 - vecMulVec u u) + ∑ s, (3 * c s) • vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
  have e := (Fintype.equivFin ι).symm
  ext l i
  rw [hJ, Matrix.of_apply, cliffTensor_jacobi (m := Fintype.card ι) a
    (fun s => c ((Fintype.equivFin ι).symm s)) (fun s => J ((Fintype.equivFin ι).symm s))
    (CT := S) (fun i j k l => by
      rw [hS, (Fintype.equivFin ι).symm.sum_comp (fun s => c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))])
    (fun s => hs _) hu l i,
    (Fintype.equivFin ι).symm.sum_comp (fun s => (3 * c s) • vecMulVec ((J s).mulVec u) ((J s).mulVec u))]

/-- A curvature tensor with a Clifford decomposition of the Jacobi operators has a Clifford structure. -/
lemma asm (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) {ι : Type} [Fintype ι]
    (a : ℝ) (c : ι → ℝ) (J : ι → Matrix (Fin 16) (Fin 16) ℝ) (hs : ∀ s, (J s).transpose = -J s)
    (hq : ∀ s, J s * J s = -1) (hac : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (hR : ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      Jac R u = a • (1 - vecMulVec u u) + ∑ s, (3 * c s) • vecMulVec ((J s).mulVec u) ((J s).mulVec u)) :
    ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 16) (Fin 16) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
  refine ⟨Fintype.card ι, a, fun s => c ((Fintype.equivFin ι).symm s),
    fun s => J ((Fintype.equivFin ι).symm s), fun s => hs _, fun s => hq _,
    fun s t hst => hac _ _ fun h => hst ((Fintype.equivFin ι).symm.injective h), fun i j k l => ?_⟩
  obtain ⟨CT, hCT⟩ : ∃ CT : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ i j k l, CT i j k l =
      a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c ((Fintype.equivFin ι).symm s) * (J ((Fintype.equivFin ι).symm s) i l * J ((Fintype.equivFin ι).symm s) j k - J ((Fintype.equivFin ι).symm s) j l * J ((Fintype.equivFin ι).symm s) i k - 2 * (J ((Fintype.equivFin ι).symm s) i j * J ((Fintype.equivFin ι).symm s) k l)) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  rw [← hCT]
  refine sub_eq_zero.1 (zero_of_jacobi_zero (D := fun p q r s => R p q r s - CT p q r s)
      (fun p q r s => by
        linarith [hR.1 p q r s, cliffTensor_skew1 a _ _ hCT (fun s => hs _) p q r s])
      (fun p q r s => by
        linarith [hR.2.2 p q r s, cliffTensor_bianchi a _ _ hCT (fun s => hs _) p q r s])
      (fun u hu p s => ?_) i j k l)
  simp only [mul_sub, Finset.sum_sub_distrib]
  have e1 := congrFun (congrFun (h u hu) s) p
  have e2 := cliffTensor_jacobi a _ _ hCT (fun s => hs _) hu s p
  rw [(Fintype.equivFin ι).symm.sum_comp
    (fun s => (3 * c s) • vecMulVec ((J s).mulVec u) ((J s).mulVec u))] at e2
  rw [hJ, Matrix.of_apply] at e1
  rw [e1, e2, sub_self]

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

/-- Anticommuting complex structures have orthonormal values. -/
lemma orth {ι : Type} [DecidableEq ι] {J : ι → Matrix (Fin 16) (Fin 16) ℝ}
    (hs : ∀ s, (J s).transpose = -J s) (hq : ∀ s, J s * J s = -1)
    (hac : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1)
    (s t : ι) : (J s).mulVec u ⬝ᵥ (J t).mulVec u = if s = t then 1 else 0 := by
  have hu' : u ⬝ᵥ u = 1 := hu
  rw [skew_dot (hs s), mulVec_mulVec]
  split_ifs with h
  · subst h; rw [hq, neg_mulVec, one_mulVec, dotProduct_neg, neg_neg, hu']
  · have h1 : u ⬝ᵥ (J s * J t).mulVec u = -(u ⬝ᵥ (J t * J s).mulVec u) := by
      rw [hac s t h, neg_mulVec, dotProduct_neg]
    have h2 : u ⬝ᵥ (J s * J t).mulVec u = u ⬝ᵥ (J t * J s).mulVec u := by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      have e1 := skew_dot (hs s) u ((J t).mulVec u)
      have e2 := skew_dot (hs t) u ((J s).mulVec u)
      have e3 := dotProduct_comm ((J s).mulVec u) ((J t).mulVec u)
      linarith
    linarith

/-- The projection on the span contains the generators. -/
lemma fix {ι : Type} [Fintype ι] [DecidableEq ι] {J : ι → Matrix (Fin 16) (Fin 16) ℝ}
    (hs : ∀ s, (J s).transpose = -J s) (hq : ∀ s, J s * J s = -1)
    (hac : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1)
    (t : ι) : (∑ s, vecMulVec ((J s).mulVec u) ((J s).mulVec u)).mulVec ((J t).mulVec u) =
      (J t).mulVec u := by
  rw [sum_mulVec, Finset.sum_eq_single t]
  · rw [vecMulVec_mulVec, orth hs hq hac hu, if_pos rfl]; simp
  · intro s _ hst
    rw [vecMulVec_mulVec, orth hs hq hac hu, if_neg hst]; simp
  · simp

/-- Vectors in orthogonal eigenspaces are orthogonal. -/
lemma perp {P Q : Matrix (Fin 16) (Fin 16) ℝ} (hP : P.transpose = P) (h : P * Q = 0)
    {x y : Fin 16 → ℝ} (hx : P.mulVec x = x) (hy : Q.mulVec y = y) : x ⬝ᵥ y = 0 := by
  have : P.mulVec x ⬝ᵥ Q.mulVec y = x ⬝ᵥ (P * Q).mulVec y := by
    rw [← mulVec_mulVec, dotProduct_mulVec x P, ← mulVec_transpose, hP]
  rw [hx, hy, h, zero_mulVec, dotProduct_zero] at this
  exact this

end Extra

/-- Products of combinations of orthogonal idempotents. -/
lemma comb_mul {n : ℕ} (T : Finset ℝ) (F : ℝ → Matrix (Fin n) (Fin n) ℝ) (f g : ℝ → ℝ)
    (f2 : ∀ t ∈ T, F t * F t = F t) (f4 : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → F s * F t = 0) :
    (∑ t ∈ T, f t • F t) * (∑ t ∈ T, g t • F t) = ∑ t ∈ T, (f t * g t) • F t := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem s hs]
  · rw [Matrix.smul_mul, Matrix.mul_smul, f2 s hs, smul_smul]
  · intro t ht hts
    rw [Matrix.smul_mul, Matrix.mul_smul, f4 s hs t ht (Ne.symm hts), smul_zero, smul_zero]

/-- The rank of a symmetric projection is its trace. -/
lemma rank_proj {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (h1 : W.transpose = W) (h2 : W * W = W) :
    (W.rank : ℝ) = W.trace := by
  have h : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h1]
  have he : ∀ i, h.eigenvalues i = 0 ∨ h.eigenvalues i = 1 := by
    intro i
    have a1 := h.mulVec_eigenvectorBasis i
    have a2 : W.mulVec (W.mulVec (h.eigenvectorBasis i).ofLp) =
        W.mulVec (h.eigenvectorBasis i).ofLp := by rw [Matrix.mulVec_mulVec, h2]
    rw [a1, Matrix.mulVec_smul, a1, smul_smul] at a2
    have a3 : (h.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have := h.eigenvectorBasis.orthonormal.ne_zero i
      exact this (by ext j; exact congrFun h0 j)
    have a4 := smul_left_injective ℝ a3 a2
    have a5 : h.eigenvalues i * (h.eigenvalues i - 1) = 0 := by linear_combination a4
    rcases mul_eq_zero.1 a5 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (sub_eq_zero.1 h5)
  rw [h.rank_eq_card_non_zero_eigs, h.trace_eq_sum_eigenvalues, Fintype.card_subtype,
    Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases he i with h5 | h5 <;> simp [h5]

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1.H2 := by
  intro hA hB hC hS R P a ν h1 h2 h3 hP hν hrk hne
  have hR : ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) := ⟨h1, h2, h3⟩
  obtain ⟨Jac, hJ⟩ : ∃ Jac : (Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) → (Fin 16 → ℝ) →
      Matrix (Fin 16) (Fin 16) ℝ, ∀ S u, Jac S u =
      Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l := ⟨_, fun _ _ => rfl⟩
  have hone : ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ), ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) → (∀ t ∈ σ, 1 ≤ m t) → (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        Jac R u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) → 3 ≤ σ.card →
      ∃ t ∈ σ, ∃ S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac S u = E t u := by
    simp only [hJ]
    intro R σ m E hR hm hD hc
    rcases Nat.lt_or_ge 3 σ.card with h4 | h3
    · exact hA R σ m E hR hm hD (Or.inr h4)
    have h3' : σ.card = 3 := le_antisymm h3 hc
    by_cases h1 : ∃ t ∈ σ, m t = 1
    · obtain ⟨t, ht, hmt⟩ := h1
      exact ⟨t, ht, hS R σ m E hR hm hD h3' t ht hmt⟩
    · refine hA R σ m E hR hm hD (Or.inl ⟨h3', fun t ht => ?_⟩)
      have := hm t ht
      have : m t ≠ 1 := fun h => h1 ⟨t, ht, h⟩
      omega
  simp only [← hJ] at hP hrk hne
  simp only [H2, H3, ← hJ] at hB hC
  -- spectral data
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (P.roots.erase 0).toFinset := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m : ℝ → ℕ, ∀ t, m t = (P.roots.erase 0).count t := ⟨_, fun _ => rfl⟩
  have hspec : ∀ u : Fin 16 → ℝ, ∃ F : ℝ → Matrix (Fin 16) (Fin 16) ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, F t * F t = F t ∧ (F t).trace = (m t : ℝ) ∧ Jac R u * F t = t • F t) ∧
      ∑ t ∈ σ, F t = 1 - Matrix.vecMulVec u u := by
    intro u
    by_cases hu : ∑ i, u i * u i = 1
    · obtain ⟨F, hF⟩ := tan_spec (jac_symm hJ hR u) hu (jac_self hJ hR u)
      rw [hP u hu] at hF
      simp only [← hmd, ← hσ] at hF
      exact ⟨F, fun _ => hF⟩
    · exact ⟨fun _ => 0, fun h => absurd h hu⟩
  choose F hF using hspec
  obtain ⟨E, hE⟩ : ∃ E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ, ∀ t u, E t u = F u t :=
    ⟨_, fun _ _ => rfl⟩
  have hm : ∀ t ∈ σ, 1 ≤ m t := fun t ht => by
    rw [hmd]; rw [hσ] at ht
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 ht)
  have hD : (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        Jac R u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) := by
    intro u hu
    simp only [hE]
    obtain ⟨a, c⟩ := hF u hu
    obtain ⟨x, y⟩ := spec_extra (jac_symm hJ hR u) hu (jac_self hJ hR u) (F u)
      (fun t ht => (a t ht).2.2) c
    exact ⟨fun t ht => ⟨x t ht, (a t ht).1, (a t ht).2.1, (a t ht).2.2⟩, y, c⟩
  clear hF hE F
  obtain ⟨e, he⟩ : ∃ e : Fin 16 → ℝ, ∑ i, e i * e i = 1 :=
    ⟨Pi.single 0 1, by simp [Pi.single_apply]⟩
  have hdec : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac R u = ∑ t ∈ σ, t • E t u := by
    intro u hu
    rw [← Finset.sum_congr rfl fun t ht => ((hD u hu).1 t ht).2.2.2, ← Finset.mul_sum,
      (hD u hu).2.2, mul_tan (jac_self hJ hR u)]
  obtain ⟨T, hT⟩ : ∃ T, T = σ.erase a := ⟨_, rfl⟩
  have hTσ : ∀ t ∈ T, t ∈ σ := fun t ht => by rw [hT] at ht; exact Finset.mem_of_mem_erase ht
  have hTa : ∀ t ∈ T, t ≠ a := fun t ht => by rw [hT] at ht; exact Finset.ne_of_mem_erase ht
  have hM : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      Jac R u = a • (1 - Matrix.vecMulVec u u) + ∑ t ∈ T, (t - a) • E t u := by
    intro u hu
    have : ∑ t ∈ T, (t - a) • E t u = ∑ t ∈ σ, (t - a) • E t u := by
      rw [hT]
      exact Finset.sum_erase _ (by rw [sub_self, zero_smul])
    rw [this, hdec u hu, ← (hD u hu).2.2, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by module
  have hM' : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      Jac R u - a • (1 - Matrix.vecMulVec u u) = ∑ t ∈ T, (t - a) • E t u := fun u hu => by
    rw [hM u hu, add_sub_cancel_left]
  have cm : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∀ f g : ℝ → ℝ,
      (∑ t ∈ T, f t • E t u) * (∑ t ∈ T, g t • E t u) = ∑ t ∈ T, (f t * g t) • E t u :=
    fun u hu f g => comb_mul T (fun t => E t u) f g
      (fun t ht => ((hD u hu).1 t (hTσ t ht)).2.1)
      (fun s hs t ht hst => (hD u hu).2.1 s (hTσ s hs) t (hTσ t ht) hst)
  have hsT : ∑ t ∈ T, m t = ν := by
    have q1 : (∑ t ∈ T, E t e).transpose = ∑ t ∈ T, E t e := by
      rw [Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun t ht => ((hD e he).1 t (hTσ t ht)).1
    have q2 : (∑ t ∈ T, E t e) * (∑ t ∈ T, E t e) = ∑ t ∈ T, E t e := by
      simpa only [one_smul, mul_one] using cm e he (fun _ => 1) (fun _ => 1)
    have q3 : (∑ t ∈ T, E t e).trace = ((∑ t ∈ T, m t : ℕ) : ℝ) := by
      rw [Matrix.trace_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t ht => ((hD e he).1 t (hTσ t ht)).2.2.1
    have q4 := rank_proj q1 q2
    rw [q3, Nat.cast_inj] at q4
    rw [← q4, ← hrk e he, hM' e he]
    have m1 := cm e he (fun t => t - a) (fun _ => 1)
    have m2 := cm e he (fun t => (t - a)⁻¹) (fun t => t - a)
    simp only [one_smul, mul_one] at m1
    have m3 : ∑ t ∈ T, ((t - a)⁻¹ * (t - a)) • E t e = ∑ t ∈ T, E t e :=
      Finset.sum_congr rfl fun t ht => by
        rw [inv_mul_cancel₀ (sub_ne_zero.2 (hTa t ht)), one_smul]
    rw [m3] at m2
    refine le_antisymm ?_ ?_
    · conv_lhs => rw [← m2]
      exact Matrix.rank_mul_le_right _ _
    · rw [← m1]
      exact Matrix.rank_mul_le_right _ _
  have hTc : 2 ≤ T.card := by
    by_contra hc
    obtain ⟨b, hb⟩ := Finset.card_le_one_iff_subset_singleton.1 (show T.card ≤ 1 by omega)
    obtain ⟨u, hu, hn⟩ := hne (b - a)
    apply hn
    rw [hM' u hu, cm u hu, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_singleton.1 (hb ht), mul_smul]
  have hσc : 3 ≤ σ.card := by
    by_cases ha : a ∈ σ
    · have := Finset.card_erase_add_one ha
      rw [← hT] at this; omega
    · rw [Finset.erase_eq_of_notMem ha] at hT
      exfalso
      have q := congrArg Matrix.trace (hD e he).2.2
      have q1 : (Matrix.vecMulVec e e).trace = 1 := by
        rw [Matrix.trace_vecMulVec]; exact he
      rw [Matrix.trace_sum, Finset.sum_congr rfl fun t ht => ((hD e he).1 t ht).2.2.1,
        ← Nat.cast_sum, ← hT, hsT, Matrix.trace_sub, q1, Matrix.trace_one, Fintype.card_fin] at q
      rcases hν with h | h <;> rw [h] at q <;> norm_num at q
  have hall : ∀ t ∈ σ, ∃ S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac S u = E t u :=
    induct hJ hone _ R σ m E rfl hR hm hD
  -- complex structures of an eigenvalue with multiplicity at most 6
  have small : ∀ t ∈ σ, m t ≤ 6 → ∃ J : Fin (m t) → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        E t u = ∑ s, Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
    intro t ht h6
    obtain ⟨S, hS, hSE⟩ := hall t ht
    obtain ⟨J, j1, j2, j3, j4⟩ := hB (m t) S h6 hS (fun u hu => by
      rw [hSE u hu]
      exact ⟨((hD u hu).1 t ht).2.1, ((hD u hu).1 t ht).2.2.1⟩)
    refine ⟨J, j1, j2, j3, fun u hu => ?_⟩
    rw [← hSE u hu, jac_fam hJ 0 (fun _ => 1 / 3) J j1
      (fun i j k l => by rw [j4, Finset.mul_sum, zero_mul, zero_add]) hu]
    simp
  by_cases hsm : ∀ t ∈ T, m t ≤ 6
  · have hch : ∀ t : T, ∃ J : Fin (m t) → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        E t u = ∑ s, Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u) :=
      fun t => small t (hTσ t t.2) (hsm t t.2)
    choose J j1 j2 j3 j4 using hch
    refine asm hJ (ι := Σ t : T, Fin (m t)) a (fun x => ((x.1 : ℝ) - a) / 3) (fun x => J x.1 x.2)
      (fun x => j1 _ _) (fun x => j2 _ _) ?_ hR ?_
    · rintro ⟨s, x⟩ ⟨t, y⟩ hst
      by_cases h : s = t
      · subst h
        exact j3 s x y fun h => hst (by rw [h])
      · refine anti (j1 _ _) (j1 _ _) fun u hu => ?_
        have hst' : (s : ℝ) ≠ t := fun h' => h (Subtype.ext h')
        refine perp ((hD u hu).1 s (hTσ s s.2)).1
          ((hD u hu).2.1 s (hTσ s s.2) t (hTσ t t.2) hst') ?_ ?_
        · rw [j4 s u hu]; exact fix (j1 s) (j2 s) (j3 s) hu x
        · rw [j4 t u hu]; exact fix (j1 t) (j2 t) (j3 t) hu y
    · intro u hu
      rw [hM u hu, Fintype.sum_sigma, ← Finset.sum_coe_sort T]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [j4 t u hu, Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        rw [show 3 * (((t : ℝ) - a) / 3) = t - a by ring]
  -- the pattern 7, 1, 7
  push Not at hsm
  obtain ⟨b, hb, hb6⟩ := hsm
  have s1 := Finset.add_sum_erase T m hb
  have s2 : (T.erase b).card ≤ ∑ t ∈ T.erase b, m t := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun t ht => hm t (hTσ t (Finset.mem_of_mem_erase ht))
  have s3 := Finset.card_erase_add_one hb
  have hb7 : m b = 7 := by omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (show (T.erase b).card = 1 by omega)
  have hsT' : s ∈ T.erase b := by rw [hs]; simp
  have hsb := Finset.ne_of_mem_erase hsT'
  have hs1 := Finset.mem_of_mem_erase hsT'
  have hms : m s = 1 := by
    rw [hs, Finset.sum_singleton] at s1 s2
    have := hm s (hTσ s hs1)
    omega
  have hMs : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      Jac R u = a • (1 - Matrix.vecMulVec u u) + ((b - a) • E b u + (s - a) • E s u) := by
    intro u hu
    rw [hM u hu, ← Finset.add_sum_erase T _ hb, hs, Finset.sum_singleton]
  obtain ⟨K, k1, k2, k3⟩ : ∃ K : Matrix (Fin 16) (Fin 16) ℝ, K.transpose = -K ∧ K * K = -1 ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        E s u = Matrix.vecMulVec (K.mulVec u) (K.mulVec u) := by
    have h := small s (hTσ s hs1) (by omega)
    rw [hms] at h
    obtain ⟨J, j1, j2, -, j4⟩ := h
    exact ⟨J 0, j1 0, j2 0, fun u hu => by rw [j4 u hu, Fin.sum_univ_one]⟩
  obtain ⟨S, hSc, hSE⟩ := hall b (hTσ b hb)
  have hsK : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (E b u).mulVec (K.mulVec u) = 0 := by
    intro u hu
    have hx : (E s u).mulVec (K.mulVec u) = K.mulVec u := by
      have := fix (ι := Unit) (J := fun _ => K) (fun _ => k1) (fun _ => k2)
        (fun x y h => absurd (Subsingleton.elim x y) h) hu ()
      rw [k3 u hu]; simpa using this
    rw [← hx, Matrix.mulVec_mulVec, (hD u hu).2.1 b (hTσ b hb) s (hTσ s hs1) hsb.symm,
      Matrix.zero_mulVec]
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := hC S K hSc k1 k2 (fun u hu => by
    rw [hSE u hu]
    exact ⟨((hD u hu).1 b (hTσ b hb)).2.1, by rw [((hD u hu).1 b (hTσ b hb)).2.2.1, hb7]; norm_num,
      hsK u hu⟩)
  have fin : ∀ p q r : ℝ, (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac R u =
      p • (1 - Matrix.vecMulVec u u) + (q • Matrix.vecMulVec (K.mulVec u) (K.mulVec u) +
        r • ∑ x, Matrix.vecMulVec ((J x).mulVec u) ((J x).mulVec u))) → ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 16) (Fin 16) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
    intro p q r h
    refine asm hJ (ι := Option (Fin 7)) p (fun x => (x.elim q fun _ => r) / 3)
      (fun x => x.elim K J) ?_ ?_ ?_ hR ?_
    · rintro (_ | x)
      · exact k1
      · exact j1 x
    · rintro (_ | x)
      · exact k2
      · exact j2 x
    · rintro (_ | x) (_ | y) hxy
      · exact absurd rfl hxy
      · simp only [Option.elim]; rw [j4 y, neg_neg]
      · exact j4 x
      · exact j3 x y fun h => hxy (by rw [h])
    · intro u hu
      rw [h u hu, Fintype.sum_option, Finset.smul_sum]
      simp only [Option.elim]
      rw [show 3 * (q / 3) = q by ring, show 3 * (r / 3) = r by ring]
  rcases j5 with j5 | j5
  · refine fin a (s - a) (b - a) fun u hu => ?_
    have : E b u = ∑ x, Matrix.vecMulVec ((J x).mulVec u) ((J x).mulVec u) := by
      rw [← hSE u hu, jac_fam hJ 0 (fun _ => 1 / 3) J j1
        (fun i j k l => by rw [j5, Finset.mul_sum, zero_mul, zero_add]) hu]
      simp
    rw [hMs u hu, k3 u hu, this]; module
  · refine fin b (s - b) (a - b) fun u hu => ?_
    have : E b u = (1 - Matrix.vecMulVec u u) + (-Matrix.vecMulVec (K.mulVec u) (K.mulVec u) -
        ∑ x, Matrix.vecMulVec ((J x).mulVec u) ((J x).mulVec u)) := by
      rw [← hSE u hu, jac_fam hJ (ι := Option (Fin 7)) 1 (fun _ => -(1 / 3)) (fun x => x.elim K J)
        (by
          rintro (_ | x)
          · exact k1
          · exact j1 x)
        (fun i j k l => by
          rw [j5, Fintype.sum_option, ← Finset.mul_sum]
          simp only [Option.elim]
          ring) hu, Fintype.sum_option, ← Finset.smul_sum]
      simp only [Option.elim]
      module
    rw [hMs u hu, k3 u hu, this]; module

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1
