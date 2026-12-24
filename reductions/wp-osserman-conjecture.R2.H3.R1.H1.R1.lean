import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1
import Mathlib

/-
Algebraic Osserman curvature tensors on Euclidean space of dimension 16, split by the multiplicities
of the Jacobi eigenvalues (Nikolayevsky, Osserman conjecture in dimension n not 8, 16, Theorem 2, and
arXiv 0910.1645, Conjecture A).

Proved here: the Lagrange eigenprojections of the Jacobi operators are continuous orthogonal tangent
plane fields on the unit sphere of dimension 15; by H3 one of them has rank at least 7; so one scalar a
exists for which J(u) - a (1 - u u^T) has the same rank nu at all unit vectors u, with nu at most 8.

Remaining hypotheses:
* H1: nu = 7 or nu = 8. This is Conjecture A of arXiv 0910.1645, the open core. The tensor of the
  Cayley projective plane occurs here and nowhere else.
* H2: nu = 6. Known theorem: the tensor has a Clifford structure.
* H3: topology of the sphere of dimension 15: an orthogonal splitting of the tangent bundle has a
  summand of rank at least 7 (clutching functions and the Adams vector field theorem).
* H4: nu at most 5. Known theorem (3 nu at most 16): the tensor has a Clifford structure.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1

open scoped BigOperators

/-- The open core. After a scalar tangent part is subtracted, the Jacobi operators have constant rank
7 or 8. Then the curvature tensor has a Clifford structure or a Cayley structure. -/
def H1 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (P : Polynomial ℝ) (a : ℝ) (ν : ℕ),
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
    (ν = 7 ∨ ν = 8) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
        a • (1 - Matrix.vecMulVec u u)).rank = ν) →
    (∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 16) (Fin 16) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) ∨
    (∃ (a b : ℝ) (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ),
      P.IsRoot (a + b) ∧ P.IsRoot (a - 2 * b) ∧
      (∀ s, (S s).transpose = S s) ∧
      (∀ s, S s * S s = 1) ∧
      (∀ s t, s ≠ t → S s * S t = -(S t * S s)) ∧
      ∀ i j k l, R i j k l =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        b * ∑ s, (S s i l * S s j k - S s j l * S s i k))

/-- After a scalar tangent part is subtracted, the Jacobi operators have constant rank 6. Then the
curvature tensor has a Clifford structure. -/
def H2 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (P : Polynomial ℝ) (a : ℝ) (ν : ℕ),
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
    ν = 6 →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
        a • (1 - Matrix.vecMulVec u u)).rank = ν) →
    ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 16) (Fin 16) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))

/-- If the tangent bundle of the unit sphere of dimension 15 is an orthogonal sum of continuous plane
fields, then one of the plane fields has rank at least 7. -/
def H3 : Prop :=
  ∀ (p : ℕ) (m : Fin p → ℕ) (Q : Fin p → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    (∀ s, ContinuousOn (Q s) {u | ∑ i, u i * u i = 1}) →
    (∀ s u, ∑ i, u i * u i = 1 → (Q s u).transpose = Q s u) →
    (∀ s u, ∑ i, u i * u i = 1 → Q s u * Q s u = Q s u) →
    (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → Q s u * Q t u = 0) →
    (∀ u, ∑ i, u i * u i = 1 → ∑ s, Q s u = 1 - Matrix.vecMulVec u u) →
    (∀ s u, ∑ i, u i * u i = 1 → (Q s u).trace = m s) →
    ∃ s, 7 ≤ m s

/-- After a scalar tangent part is subtracted, the Jacobi operators have constant rank at most 5.
Then the curvature tensor has a Clifford structure. -/
def H4 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (P : Polynomial ℝ) (a : ℝ) (ν : ℕ),
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
    ν ≤ 5 →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
        a • (1 - Matrix.vecMulVec u u)).rank = ν) →
    ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 16) (Fin 16) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))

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

end Engine

/-- Rank-one deflation: subtracting a multiple of the projection on a unit eigenvector changes the
characteristic polynomial in a way that depends only on the polynomial and the eigenvalue. -/
lemma deflate_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∑ i, w i * w i = 1)
    (μ c : ℝ) (hA : A.mulVec w = μ • w) (x : ℝ) (hx : x ≠ μ) :
    (A - c • Matrix.vecMulVec w w).charpoly.eval x * (x - μ) =
      A.charpoly.eval x * (x - μ + c) := by
  have hx' : x - μ ≠ 0 := sub_ne_zero.2 hx
  have hww : w ⬝ᵥ w = 1 := hw
  have key : Matrix.scalar (Fin n) x - (A - c • Matrix.vecMulVec w w) =
      (Matrix.scalar (Fin n) x - A) *
        (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w) := by
    have h1 : (Matrix.scalar (Fin n) x - A) * Matrix.vecMulVec ((c / (x - μ)) • w) w =
        c • Matrix.vecMulVec w w := by
      rw [Matrix.mul_vecMulVec, Matrix.mulVec_smul, Matrix.sub_mulVec, hA]
      have : (Matrix.scalar (Fin n) x).mulVec w = x • w := by
        ext i
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      rw [this, ← sub_smul, smul_smul, div_mul_cancel₀ _ hx', Matrix.smul_vecMulVec]
    rw [Matrix.mul_add, h1, Matrix.mul_one]
    abel
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, key, Matrix.det_mul]
  have hd : (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w).det = 1 + c / (x - μ) := by
    rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    rw [dotProduct_smul, hww]
    simp
  rw [hd]
  field_simp

/-- Two real polynomials that agree away from one point are equal. -/
lemma poly_eq_of_ne {p q : Polynomial ℝ} (μ : ℝ) (h : ∀ x, x ≠ μ → p.eval x = q.eval x) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q
    ((Set.finite_singleton μ).infinite_compl.mono fun x hx => h x hx)

/-- The Jacobi operator of a curvature tensor kills its own direction. -/
lemma jac_self {n : ℕ} {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (u : Fin n → ℝ) :
    (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec u = 0 := by
  ext l
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Finset.sum_mul]
  have hs : ∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i =
      -∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [h1 j i k l]
    ring
  linarith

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

/-- One eigenvalue of the Jacobi operators has multiplicity at least 7. After the corresponding
scalar tangent part is subtracted, the operators have constant rank at most 8. -/
lemma rank_bound {n : ℕ} (hn : n = 16)
    (hT : ∀ (p : ℕ) (m : Fin p → ℕ) (Q : Fin p → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, ContinuousOn (Q s) {u | ∑ i, u i * u i = 1}) →
      (∀ s u, ∑ i, u i * u i = 1 → (Q s u).transpose = Q s u) →
      (∀ s u, ∑ i, u i * u i = 1 → Q s u * Q s u = Q s u) →
      (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → Q s u * Q t u = 0) →
      (∀ u, ∑ i, u i * u i = 1 → ∑ s, Q s u = 1 - Matrix.vecMulVec u u) →
      (∀ s u, ∑ i, u i * u i = 1 → (Q s u).trace = m s) → ∃ s, 7 ≤ m s)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (P : Polynomial ℝ)
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hP : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) :
    ∃ (a : ℝ) (ν : ℕ), ν ≤ 8 ∧ ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
        ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
          a • (1 - Matrix.vecMulVec u u)).rank = ν := by
  have hps := pair_symm h1 h2 h3
  obtain ⟨J, hJ⟩ : ∃ J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, ∀ u, J u =
      Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := ⟨_, fun _ => rfl⟩
  simp only [← hJ] at hP ⊢
  have hJs : ∀ u, (J u).transpose = J u := by
    intro u
    ext l i
    rw [hJ, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have : R l k j i = R i j k l := by rw [hps l k j i, h1 j i l k, h2 i j l k, neg_neg]
    rw [this]
    ring
  have hJu : ∀ u, (J u).mulVec u = 0 := fun u => by rw [hJ]; exact jac_self h1 u
  have hJc : Continuous J := by
    have : J = fun u => Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := funext hJ
    rw [this]
    refine continuous_matrix fun l i => ?_
    simp only [Matrix.of_apply]
    fun_prop
  obtain ⟨K, hK⟩ := Infinite.exists_notMem_finset (insert 0 P.roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, not_or] at hK
  obtain ⟨hK0, hKP⟩ := hK
  obtain ⟨A, hA⟩ : ∃ A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, ∀ u, A u =
      J u - (-K) • Matrix.vecMulVec u u := ⟨_, fun _ => rfl⟩
  have hAs : ∀ u, (A u).transpose = A u := by
    intro u
    rw [hA, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec, hJs]
  have hAc : Continuous A := by
    have : A = fun u => J u - (-K) • Matrix.vecMulVec u u := funext hA
    rw [this]
    have h5 : Continuous fun u : Fin n → ℝ => Matrix.vecMulVec u u :=
      continuous_id.matrix_vecMulVec continuous_id
    exact hJc.sub (h5.const_smul (-K))
  have hAu : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 → (A u).mulVec u = K • u := by
    intro u hu
    have hu' : u ⬝ᵥ u = 1 := hu
    rw [hA, Matrix.sub_mulVec, hJu, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hu']
    simp
  have hev : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (A u).charpoly * Polynomial.X = P * (Polynomial.X - Polynomial.C K) := by
    intro u hu
    refine poly_eq_of_ne 0 fun x hx => ?_
    have := deflate_eval (J u) u hu 0 (-K) (by rw [hJu, zero_smul]) x hx
    rw [← hA, hP u hu] at this
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C]
    linear_combination this
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, ∑ i, e i * e i = 1 :=
    ⟨Pi.single ⟨0, by omega⟩ 1, by simp [Pi.single_apply]⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = (A e).charpoly := ⟨_, rfl⟩
  have hAP : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 → (A u).charpoly = P' := by
    intro u hu
    have := (hev u hu).trans (hev e he).symm
    rw [← hP'] at this
    exact mul_right_cancel₀ Polynomial.X_ne_zero this
  have hcK : P'.roots.count K = 1 := by
    have hPm : P ≠ 0 := by
      rw [← hP e he]
      exact (Matrix.charpoly_monic _).ne_zero
    have hPm' : P' ≠ 0 := by
      rw [hP']
      exact (Matrix.charpoly_monic _).ne_zero
    have h0c : ({0} : Multiset ℝ).count K = 0 :=
      Multiset.count_eq_zero.2 fun h => hK0 (Multiset.mem_singleton.1 h)
    have h5 : ((A e).charpoly * Polynomial.X).roots.count K =
        (P * (Polynomial.X - Polynomial.C K)).roots.count K := by rw [hev e he]
    rw [← hP', Polynomial.roots_mul (mul_ne_zero hPm' Polynomial.X_ne_zero),
      Polynomial.roots_mul (mul_ne_zero hPm (Polynomial.X_sub_C_ne_zero K)),
      Multiset.count_add, Multiset.count_add, Polynomial.roots_X, Polynomial.roots_X_sub_C,
      Multiset.count_eq_zero.2 hKP, Multiset.count_singleton_self, h0c] at h5
    omega
  -- the eigenprojections
  obtain ⟨q, hq⟩ : ∃ q : ℝ → Polynomial ℝ, ∀ t, q t = Lagrange.basis P'.roots.toFinset id t :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ, ∀ u t, F u t =
      Polynomial.aeval (A u) (q t) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = P'.roots.toFinset.erase K := ⟨_, rfl⟩
  have hSm : ∀ t ∈ S, t ∈ P'.roots.toFinset ∧ t ≠ K := by
    intro t ht
    rw [hS, Finset.mem_erase] at ht
    exact ⟨ht.2, ht.1⟩
  have props : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ S, (F u t).transpose = F u t ∧ F u t * F u t = F u t ∧ A u * F u t = t • F u t ∧
        (F u t).mulVec u = 0 ∧ (F u t).trace = (P'.roots.count t : ℝ)) ∧
      ∀ s ∈ S, ∀ t ∈ S, s ≠ t → F u s * F u t = 0 := by
    intro u hu
    obtain ⟨-, a2, a3, -⟩ := spec_decomp (hAs u)
    rw [hAP u hu] at a2 a3
    simp only [← hq, ← hF] at a2 a3
    refine ⟨fun t ht => ?_, fun s hs t ht hst => a3 s (hSm s hs).1 t (hSm t ht).1 hst⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := a2 t (hSm t ht).1
    refine ⟨b1, b2, b3, ?_, b5⟩
    have h6 := congrArg (fun M => Matrix.mulVec M u) b4
    simp only [← Matrix.mulVec_mulVec, hAu u hu, Matrix.mulVec_smul, Matrix.smul_mulVec] at h6
    have h7 : (K - t) • (F u t).mulVec u = 0 := by rw [sub_smul, h6, sub_self]
    exact (smul_eq_zero.1 h7).resolve_left (sub_ne_zero.2 (Ne.symm (hSm t ht).2))
  have hsum : ∑ t ∈ S, P'.roots.count t = n - 1 := by
    have h5 := Multiset.toFinset_sum_count_eq P'.roots
    have h6 : P'.roots.card = n := by rw [hP']; exact (spec_decomp (hAs e)).1
    have h7 : K ∈ P'.roots.toFinset := by
      rw [Multiset.mem_toFinset, ← Multiset.one_le_count_iff_mem, hcK]
    rw [h6, ← Finset.add_sum_erase _ _ h7, hcK, ← hS] at h5
    omega
  -- partial sums
  have psum : ∀ T ⊆ S, ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ t ∈ T, F u t).transpose = ∑ t ∈ T, F u t ∧
      (∑ t ∈ T, F u t) * (∑ t ∈ T, F u t) = ∑ t ∈ T, F u t ∧
      (∑ t ∈ T, F u t).mulVec u = 0 ∧
      (∑ t ∈ T, F u t).trace = ((∑ t ∈ T, P'.roots.count t : ℕ) : ℝ) := by
    intro T hT u hu
    obtain ⟨a1, a2⟩ := props u hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun t ht => (a1 t (hT ht)).1
    · have := comb_mul T (F u) (fun _ => 1) (fun _ => 1) (fun t ht => (a1 t (hT ht)).2.1)
        (fun s hs t ht hst => a2 s (hT hs) t (hT ht) hst)
      simpa only [one_smul, mul_one] using this
    · rw [Matrix.sum_mulVec]
      exact Finset.sum_eq_zero fun t ht => (a1 t (hT ht)).2.2.2.1
    · rw [Matrix.trace_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t ht => (a1 t (hT ht)).2.2.2.2
  have hall : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 → ∑ t ∈ S, F u t = 1 - Matrix.vecMulVec u u := by
    intro u hu
    obtain ⟨b1, b2, b3, b4⟩ := psum S (Finset.Subset.refl _) u hu
    obtain ⟨c1, c2, c3, c4⟩ := compl hu b1 b2 b3
    refine (sub_eq_zero.1 (eq_zero_of_proj_trace_zero c1 c2 ?_)).symm
    rw [c4, b4, hsum, Nat.cast_sub (by omega)]
    push_cast
    ring
  obtain ⟨a, haS, ha7⟩ : ∃ a ∈ S, 7 ≤ P'.roots.count a := by
    obtain ⟨s, hs⟩ := hT (Fintype.card S) (fun s => P'.roots.count ((Fintype.equivFin S).symm s : ℝ))
      (fun s u => F u ((Fintype.equivFin S).symm s : ℝ))
      (fun s => by
        refine Continuous.continuousOn ?_
        simp only [hF]
        exact (q _).continuous_aeval.comp hAc)
      (fun s u hu => ((props u hu).1 _ ((Fintype.equivFin S).symm s).2).1)
      (fun s u hu => ((props u hu).1 _ ((Fintype.equivFin S).symm s).2).2.1)
      (fun s t u hst hu => (props u hu).2 _ ((Fintype.equivFin S).symm s).2 _
        ((Fintype.equivFin S).symm t).2
        (fun h => hst ((Fintype.equivFin S).symm.injective (Subtype.ext h))))
      (fun u hu => by
        rw [(Fintype.equivFin S).symm.sum_comp (fun t : S => F u (t : ℝ)),
          Finset.sum_coe_sort S (fun t => F u t)]
        exact hall u hu)
      (fun s u hu => ((props u hu).1 _ ((Fintype.equivFin S).symm s).2).2.2.2.2)
    exact ⟨_, ((Fintype.equivFin S).symm s).2, hs⟩
  have hsa := Finset.add_sum_erase S (fun t => P'.roots.count t) haS
  refine ⟨a, ∑ t ∈ S.erase a, P'.roots.count t, by omega, fun u hu => ?_⟩
  obtain ⟨a1, a2⟩ := props u hu
  have hu' : u ⬝ᵥ u = 1 := hu
  have hone := hall u hu
  have hJF : ∀ t ∈ S, J u * F u t = t • F u t := by
    intro t ht
    obtain ⟨b1, b2, b3, b4, b5⟩ := a1 t ht
    have h5 : Matrix.vecMulVec u u * F u t = 0 := by
      rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, b1, b4, Matrix.vecMulVec_zero]
    have h6 : J u = A u + (-K) • Matrix.vecMulVec u u := by rw [hA, sub_add_cancel]
    rw [h6, Matrix.add_mul, b3, Matrix.smul_mul, h5, smul_zero, add_zero]
  have hJsum : J u - a • (1 - Matrix.vecMulVec u u) = ∑ t ∈ S.erase a, (t - a) • F u t := by
    have h5 : J u = ∑ t ∈ S, t • F u t := by
      have h6 : J u * (1 - Matrix.vecMulVec u u) = J u := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hJu, Matrix.zero_vecMulVec,
          sub_zero]
      rw [← h6, ← hone, Finset.mul_sum]
      exact Finset.sum_congr rfl hJF
    rw [h5, ← hone, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ haS]
    simp only [← sub_smul, sub_self, zero_add]
  have hsub : S.erase a ⊆ S := Finset.erase_subset _ _
  have m1 := comb_mul (S.erase a) (F u) (fun t => t - a) (fun _ => 1)
    (fun t ht => (a1 t (hsub ht)).2.1) (fun s hs t ht hst => a2 s (hsub hs) t (hsub ht) hst)
  have m2 := comb_mul (S.erase a) (F u) (fun t => (t - a)⁻¹) (fun t => t - a)
    (fun t ht => (a1 t (hsub ht)).2.1) (fun s hs t ht hst => a2 s (hsub hs) t (hsub ht) hst)
  simp only [one_smul, mul_one] at m1
  have m3 : ∑ t ∈ S.erase a, ((t - a)⁻¹ * (t - a)) • F u t = ∑ t ∈ S.erase a, F u t :=
    Finset.sum_congr rfl fun t ht => by
      rw [inv_mul_cancel₀ (sub_ne_zero.2 (Finset.ne_of_mem_erase ht)), one_smul]
  rw [m3] at m2
  obtain ⟨b1, b2, b3, b4⟩ := psum (S.erase a) hsub u hu
  have hr : (∑ t ∈ S.erase a, F u t).rank = ∑ t ∈ S.erase a, P'.roots.count t := by
    have := rank_proj b1 b2
    rw [b4] at this
    exact_mod_cast this
  rw [hJsum, ← hr]
  refine le_antisymm ?_ ?_
  · rw [← m1]
    exact Matrix.rank_mul_le_right _ _
  · conv_lhs => rw [← m2]
    exact Matrix.rank_mul_le_right _ _

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H3_R1.H1 := by
  intro hA h6 hT h5 R P h1 h2 h3 hP
  obtain ⟨a, ν, hν, hrk⟩ := rank_bound rfl hT R P h1 h2 h3 hP
  by_cases hν5 : ν ≤ 5
  · exact Or.inl (h5 R P a ν h1 h2 h3 hP hν5 hrk)
  by_cases hν6 : ν = 6
  · exact Or.inl (h6 R P a ν h1 h2 h3 hP hν6 hrk)
  · exact hA R P a ν h1 h2 h3 hP (by omega) hrk

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1
