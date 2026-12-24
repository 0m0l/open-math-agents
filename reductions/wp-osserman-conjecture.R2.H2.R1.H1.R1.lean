import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1
import Mathlib

/-
Odd dimension n >= 5: the algebraic Osserman statement follows from topology of the sphere.

If the characteristic polynomial of the Jacobi operators is constant on the unit sphere, then each
spectral projection is a fixed polynomial in the Jacobi operator. So it is a continuous field of
orthogonal projections on the sphere, tangent to the sphere, of constant rank. This file proves
that step, passes to the complementary projection when the rank is large, and proves that a scalar
Jacobi operator forces constant curvature by polarization and the first Bianchi identity.

Remaining hypotheses, both for the even-dimensional sphere in odd dimension n >= 5:
* H1: there is no continuous field of tangent lines.
* H2: there is no continuous field of tangent r-planes with 2 <= r and 2 r + 1 <= n.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H1_R1

open scoped BigOperators

/-- An even-dimensional sphere has no continuous field of tangent lines. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) →
    ¬ ∀ u, ∑ i, u i * u i = 1 → (Q u).trace = 1

/-- An even-dimensional sphere has no continuous field of tangent planes of rank between two and
half of the dimension of the sphere. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ r : ℕ, 2 ≤ r → 2 * r + 1 ≤ n →
    ∀ Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) →
    ¬ ∀ u, ∑ i, u i * u i = 1 → (Q u).trace = r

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
  · rw [← hs]
    exact Unitary.coe_star_mul_self _
  · rw [← hs]
    exact Unitary.coe_mul_star_self _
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
      · subst hij
        simp
      · simp [hij]
    rw [this, Matrix.mul_smul, Matrix.smul_mul]

/-- The spectral projection of a symmetric matrix for one eigenvalue. -/
lemma spec_proj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) {q : Polynomial ℝ} {t : ℝ}
    (hq1 : q.eval t = 1) (hq0 : ∀ s ∈ A.charpoly.roots, s ≠ t → q.eval s = 0) :
    (Polynomial.aeval A q).transpose = Polynomial.aeval A q ∧
    Polynomial.aeval A q * Polynomial.aeval A q = Polynomial.aeval A q ∧
    A * Polynomial.aeval A q = t • Polynomial.aeval A q ∧
    Polynomial.aeval A q * A = t • Polynomial.aeval A q ∧
    (Polynomial.aeval A q).trace = (A.charpoly.roots.count t : ℝ) := by
  obtain ⟨V, d, h1, h2, hAd, hP⟩ := spec hA
  have hroots : A.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hP]
    have := Polynomial.roots_multiset_prod_X_sub_C (Multiset.map d Finset.univ.val)
    rw [Multiset.map_map] at this
    exact this
  have hd : ∀ i, q.eval (d i) = if d i = t then 1 else 0 := by
    intro i
    split_ifs with h
    · rw [h, hq1]
    · refine hq0 _ ?_ h
      rw [hroots]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have hae : Polynomial.aeval A q =
      V * Matrix.diagonal (fun i => if d i = t then (1 : ℝ) else 0) * V.transpose := by
    conv_lhs => rw [hAd]
    rw [aeval_conj h1 h2]
    simp only [hd]
  have hmul : ∀ a b : Fin n → ℝ, (V * Matrix.diagonal a * V.transpose) *
      (V * Matrix.diagonal b * V.transpose) =
      V * Matrix.diagonal (fun i => a i * b i) * V.transpose := by
    intro a b
    have : (V * Matrix.diagonal a * V.transpose) * (V * Matrix.diagonal b * V.transpose) =
        V * Matrix.diagonal a * (V.transpose * V) * (Matrix.diagonal b * V.transpose) := by
      simp only [Matrix.mul_assoc]
    rw [this, h1, Matrix.mul_one, ← Matrix.diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
  have hsm : t • (V * Matrix.diagonal (fun i => if d i = t then (1 : ℝ) else 0) * V.transpose) =
      V * Matrix.diagonal (fun i => t * if d i = t then (1 : ℝ) else 0) * V.transpose := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hae]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  · rw [hae, hmul]
    congr 3
    funext i
    split_ifs <;> simp
  · rw [hae, hsm]
    conv_lhs => rw [hAd]
    rw [hmul]
    congr 3
    funext i
    split_ifs with h
    · rw [h]
    · simp
  · rw [hae, hsm]
    conv_lhs => rw [hAd]
    rw [hmul]
    congr 3
    funext i
    split_ifs with h
    · rw [h, mul_comm]
    · simp
  · rw [hae, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one,
      Matrix.trace_diagonal, hroots, Finset.sum_boole, Multiset.count_map]
    simp only [Finset.card, Finset.filter_val, eq_comm]

/-- A symmetric matrix whose characteristic roots are all zero is zero. -/
lemma eq_zero_of_roots {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (h : ∀ s ∈ A.charpoly.roots, s = 0) : A = 0 := by
  obtain ⟨V, d, h1, h2, hAd, hP⟩ := spec hA
  have hroots : A.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hP]
    have := Polynomial.roots_multiset_prod_X_sub_C (Multiset.map d Finset.univ.val)
    rw [Multiset.map_map] at this
    exact this
  have hd : d = 0 := by
    funext i
    refine h _ ?_
    rw [hroots]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  rw [hAd, hd]
  simp

lemma trace_sq {E : Matrix (Fin n) (Fin n) ℝ} (h1 : E.transpose = E) (h2 : E * E = E) :
    E.trace = ∑ i, ∑ j, E i j * E i j := by
  conv_lhs => rw [← h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : E j i = E i j := by
    conv_lhs => rw [← h1]
    rfl
  rw [this]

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
    ext i j
    simp [Matrix.vecMulVec_apply]
  have a2 : Matrix.vecMulVec u u * Q = 0 := by
    rw [Matrix.vecMulVec_mul, h4]
    ext i j
    simp [Matrix.vecMulVec_apply]
  have a3 : Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hu', one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_sub, h1, Matrix.transpose_one]
    congr 2
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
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

/-- A Jacobi operator that is one fixed scalar on each tangent space of the unit sphere forces
constant curvature. -/
lemma of_scalar {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (K : ℝ)
    (hK : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 → ∀ i l, ∑ j, ∑ k, u j * u k * R i j k l =
      K * ((if i = l then 1 else 0) - u l * u i)) (i j k l : Fin n) :
    R i j k l = K * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) := by
  -- all vectors, by scaling
  have hv : ∀ v : Fin n → ℝ, ∀ i l, ∑ j, ∑ k, v j * v k * R i j k l =
      K * ((∑ a, v a * v a) * (if i = l then 1 else 0) - v l * v i) := by
    intro v i l
    by_cases h0 : ∑ a, v a * v a = 0
    · have hz : ∀ a, v a = 0 := by
        intro a
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (v a))).1 h0 a
          (Finset.mem_univ a)
        exact mul_self_eq_zero.1 this
      simp [hz]
    · have hp : 0 < ∑ a, v a * v a :=
        lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg (v a)) (Ne.symm h0)
      set q := ∑ a, v a * v a with hq
      have hs : (Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ = q⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hp.le]
      have e1 : ∀ a b, ((Real.sqrt q)⁻¹ * v a) * ((Real.sqrt q)⁻¹ * v b) = q⁻¹ * (v a * v b) := by
        intro a b
        rw [← hs]
        ring
      have h := hK (fun a => (Real.sqrt q)⁻¹ * v a) (by
        simp only [e1, ← Finset.mul_sum]
        rw [← hq]
        exact inv_mul_cancel₀ hp.ne') i l
      simp only [e1, mul_assoc q⁻¹, ← Finset.mul_sum] at h
      have h' : q * (q⁻¹ * ∑ j, ∑ k, v j * v k * R i j k l) =
          q * (K * ((if i = l then 1 else 0) - q⁻¹ * (v l * v i))) := by rw [h]
      rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at h'
      rw [h']
      field_simp
  -- polarization
  have hp : ∀ i j k l, R i j k l + R i k j l =
      K * (2 * (if j = k then 1 else 0) * (if i = l then 1 else 0) -
        (if l = j then 1 else 0) * (if i = k then 1 else 0) -
        (if l = k then 1 else 0) * (if i = j then 1 else 0)) := by
    intro i j k l
    have key : ∀ x y : Fin n → ℝ, ∑ a, ∑ b, (x a * y b + y a * x b) * R i a b l =
        K * (2 * (∑ a, x a * y a) * (if i = l then 1 else 0) - x l * y i - y l * x i) := by
      intro x y
      have e1 := hv (fun a => x a + y a) i l
      have e2 := hv x i l
      have e3 := hv y i l
      have s1 : ∑ a, ∑ b, (x a * y b + y a * x b) * R i a b l =
          ∑ a, ∑ b, (x a + y a) * (x b + y b) * R i a b l - ∑ a, ∑ b, x a * x b * R i a b l -
            ∑ a, ∑ b, y a * y b * R i a b l := by
        simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have s2 : ∑ a, (x a + y a) * (x a + y a) =
          ∑ a, x a * x a + 2 * ∑ a, x a * y a + ∑ a, y a * y a := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [s1, e1, e2, e3, s2]
      ring
    have h := key (fun a => if a = j then 1 else 0) (fun a => if a = k then 1 else 0)
    have s3 : ∑ a, ∑ b, ((if a = j then (1 : ℝ) else 0) * (if b = k then 1 else 0) +
        (if a = k then 1 else 0) * (if b = j then 1 else 0)) * R i a b l =
        R i j k l + R i k j l := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one,
        mul_zero]
      simp
    have s4 : ∑ a, (if a = j then (1 : ℝ) else 0) * (if a = k then 1 else 0) =
        if j = k then 1 else 0 := by
      by_cases hjk : j = k
      · subst hjk
        simp
      · have : k ≠ j := fun h => hjk h.symm
        simp [hjk, this]
    rw [s3, s4] at h
    exact h
  have b1 := hp i j k l
  have b2 := hp j i k l
  have b3 := h3 i j k l
  have b4 := h1 k i j l
  have b5 := h1 j i k l
  have c1 : (if l = j then (1 : ℝ) else 0) = if j = l then 1 else 0 := by simp only [eq_comm]
  have c2 : (if l = i then (1 : ℝ) else 0) = if i = l then 1 else 0 := by simp only [eq_comm]
  have c3 : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by simp only [eq_comm]
  rw [c1] at b1
  rw [c2, c3] at b2
  linarith

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1.H1 := by
  intro H1 H2 n hn ho R P h1 h2 h3 hP
  have ps := pair_symm h1 h2 h3
  -- the Jacobi field
  obtain ⟨J, hJ⟩ : ∃ J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
      ∀ u, J u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := ⟨_, fun _ => rfl⟩
  have hJa : ∀ u l i, J u l i = ∑ j, ∑ k, u j * u k * R i j k l := fun u l i => by
    rw [hJ, Matrix.of_apply]
  have hJP : ∀ u, ∑ i, u i * u i = 1 → (J u).charpoly = P := fun u hu => by
    rw [hJ]
    exact hP u hu
  have hJt : ∀ u, (J u).transpose = J u := by
    intro u
    ext l i
    rw [Matrix.transpose_apply, hJa, hJa, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [ps l k j i, h1 j i l k, h2 i j l k]
    ring
  have hJu : ∀ u, (J u).mulVec u = 0 := by
    intro u
    funext l
    simp only [Matrix.mulVec, dotProduct, hJa, Pi.zero_apply]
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
      rw [h1 j i k l]
      ring
    rw [e]
    linarith
  have hJc : Continuous J := by
    refine continuous_matrix fun l i => ?_
    simp only [hJa]
    fun_prop
  -- it is enough to have a scalar Jacobi operator
  suffices hS : ∃ K : ℝ, ∀ u, ∑ i, u i * u i = 1 → J u = K • (1 - Matrix.vecMulVec u u) by
    obtain ⟨K, hK⟩ := hS
    refine ⟨K, of_scalar h1 h3 K fun u hu i l => ?_⟩
    rw [← hJa, hK u hu, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    simp only [eq_comm]
  by_cases hz : ∀ s ∈ P.roots, s = 0
  · refine ⟨0, fun u hu => ?_⟩
    rw [zero_smul]
    refine eq_zero_of_roots (hJt u) ?_
    rw [hJP u hu]
    exact hz
  · push Not at hz
    obtain ⟨t, htP, ht0⟩ := hz
    refine ⟨t, ?_⟩
    -- the polynomial that selects the eigenvalue
    obtain ⟨q, hq1, hq0⟩ : ∃ q : Polynomial ℝ, q.eval t = 1 ∧
        ∀ s ∈ P.roots, s ≠ t → q.eval s = 0 := by
      refine ⟨Lagrange.basis P.roots.toFinset id t, ?_, ?_⟩
      · exact Lagrange.eval_basis_self (v := id) (Set.injOn_id _) (Multiset.mem_toFinset.2 htP)
      · intro s hs hst
        exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm hst) (Multiset.mem_toFinset.2 hs)
    obtain ⟨Q, hQ⟩ : ∃ Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
        ∀ u, Q u = Polynomial.aeval (J u) q := ⟨_, fun _ => rfl⟩
    have hsp : ∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u ∧ Q u * Q u = Q u ∧
        J u * Q u = t • Q u ∧ Q u * J u = t • Q u ∧ (Q u).trace = (P.roots.count t : ℝ) := by
      intro u hu
      have h := spec_proj (hJt u) (q := q) (t := t) hq1 (by rw [hJP u hu]; exact hq0)
      rw [hJP u hu, ← hQ u] at h
      exact h
    have hQu : ∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0 := by
      intro u hu
      have h := congrArg (fun A => Matrix.mulVec A u) (hsp u hu).2.2.2.1
      simp only [← Matrix.mulVec_mulVec, hJu u, Matrix.mulVec_zero, Matrix.smul_mulVec] at h
      exact (smul_eq_zero.1 h.symm).resolve_left ht0
    have hQc : Continuous Q := by
      have : Q = fun u => Polynomial.aeval (J u) q := funext hQ
      rw [this]
      exact q.continuous_aeval.comp hJc
    set r := P.roots.count t with hr
    have hr1 : 1 ≤ r := Multiset.one_le_count_iff_mem.2 htP
    have hcp := fun u hu => compl hu (hsp u hu).1 (hsp u hu).2.1 (hQu u hu)
    have hEc : Continuous fun u : Fin n → ℝ => 1 - Matrix.vecMulVec u u - Q u := by
      refine (continuous_const.sub ?_).sub hQc
      refine continuous_matrix fun i j => ?_
      simp only [Matrix.vecMulVec_apply]
      fun_prop
    -- a unit vector
    have hu0 : ∑ i, (fun a : Fin n => if a = ⟨0, by omega⟩ then (1 : ℝ) else 0) i *
        (fun a : Fin n => if a = ⟨0, by omega⟩ then (1 : ℝ) else 0) i = 1 := by
      simp
    have hrn : r + 1 ≤ n := by
      have h := (hcp _ hu0).2.2.2
      rw [trace_sq (hcp _ hu0).1 (hcp _ hu0).2.1, (hsp _ hu0).2.2.2.2] at h
      have h' : (0 : ℝ) ≤ n - 1 - r := by
        rw [← h]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
      have : ((r + 1 : ℕ) : ℝ) ≤ n := by
        push_cast
        linarith
      exact_mod_cast this
    by_cases hfull : r + 1 = n
    · intro u hu
      have h := (hcp u hu).2.2.2
      rw [(hsp u hu).2.2.2.2, trace_sq (hcp u hu).1 (hcp u hu).2.1] at h
      have hc : (n : ℝ) - 1 - r = 0 := by
        rw [← hfull]
        push_cast
        ring
      rw [hc] at h
      have hE : 1 - Matrix.vecMulVec u u - Q u = 0 := by
        ext i j
        have a1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
          Finset.sum_nonneg fun j _ => mul_self_nonneg _)).1 h i (Finset.mem_univ i)
        have a2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_self_nonneg _)).1 a1 j (Finset.mem_univ j)
        exact mul_self_eq_zero.1 a2
      have hE' : 1 - Matrix.vecMulVec u u = Q u := sub_eq_zero.1 hE
      have h5 := (hsp u hu).2.2.1
      rw [← hE', Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hJu u] at h5
      rw [← h5]
      ext i j
      simp [Matrix.vecMulVec_apply]
    · exfalso
      -- a tangent projection field of small rank does not exist
      have small : ∀ m : ℕ, 1 ≤ m → 2 * m + 1 ≤ n →
          ∀ F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, Continuous F →
          (∀ u, ∑ i, u i * u i = 1 → (F u).transpose = F u) →
          (∀ u, ∑ i, u i * u i = 1 → F u * F u = F u) →
          (∀ u, ∑ i, u i * u i = 1 → (F u).mulVec u = 0) →
          ¬ ∀ u, ∑ i, u i * u i = 1 → (F u).trace = m := by
        intro m hm1 hm2 F f1 f2 f3 f4 f5
        by_cases hm : m = 1
        · subst hm
          exact H1 n hn ho F f1.continuousOn f2 f3 f4 (by simpa using f5)
        · exact H2 n hn ho m (by omega) hm2 F f1.continuousOn f2 f3 f4 f5
      by_cases h2r : 2 * r + 1 ≤ n
      · exact small r hr1 h2r Q hQc (fun u hu => (hsp u hu).1) (fun u hu => (hsp u hu).2.1) hQu
          (fun u hu => (hsp u hu).2.2.2.2)
      · refine small (n - 1 - r) (by omega) (by omega) _ hEc (fun u hu => (hcp u hu).1)
          (fun u hu => (hcp u hu).2.1) (fun u hu => (hcp u hu).2.2.1) (fun u hu => ?_)
        rw [(hcp u hu).2.2.2, (hsp u hu).2.2.2.2, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H1_R1
