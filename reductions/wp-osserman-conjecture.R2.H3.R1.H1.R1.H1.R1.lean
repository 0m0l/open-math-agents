import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1
import Mathlib

/-
The open core of the Osserman conjecture in dimension 16 (Conjecture A of arXiv 0910.1645), split by
the number of distinct Jacobi eigenvalues on the orthogonal complement of the unit vector.

Proved here: with exactly two eigenvalues, an affine change of the curvature tensor (subtract a
multiple of the tensor of constant curvature, scale, and take the complement when the rank is 8)
makes all the Jacobi operators projections of rank 7; the structure and the two roots go back to the
original tensor.

Remaining hypotheses:
* H1: the core without parameters: Jacobi operators that are projections of rank 7. Open.
* H2: at least three distinct eigenvalues. Only a Clifford structure is possible.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1

open scoped BigOperators

/-- The open core without parameters. The Jacobi operators at the unit vectors are themselves
projections of rank 7. Then the curvature tensor is one of three explicit tensors: it is built from
seven anticommuting complex structures, or it is the complement of the tensor built from eight of
them, or it is the normalized tensor of the Cayley projective plane. -/
def H1 : Prop :=
  ∀ R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).trace = 7) →
    (∃ J : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l = 1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) ∨
    (∃ J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) -
        1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) ∨
    (∃ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (S s).transpose = S s) ∧
      (∀ s, S s * S s = 1) ∧
      (∀ s t, s ≠ t → S s * S t = -(S t * S s)) ∧
      ∀ i j k l, R i j k l =
        2 / 3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        1 / 3 * ∑ s, (S s i l * S s j k - S s j l * S s i k))

/-- At least three distinct Jacobi eigenvalues on the orthogonal complement of the unit vector: the
shifted Jacobi operators do not satisfy one common equation M * M = c M. The Cayley tensor cannot
occur, so only the Clifford structure is left. -/
def H2 : Prop :=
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
    (∀ c : ℝ, ∃ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 ∧
      ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
        a • (1 - Matrix.vecMulVec u u)) *
          ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
        a • (1 - Matrix.vecMulVec u u)) ≠
        c • ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
        a • (1 - Matrix.vecMulVec u u))) →
    ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 16) (Fin 16) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))

section Tools

variable {Jac : (Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
  {KT : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}

lemma pair_symm {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 i l j k]

lemma jac_symm (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    {S : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (h1 : ∀ i j k l, S i j k l = -S j i k l)
    (h2 : ∀ i j k l, S i j k l = -S i j l k)
    (h3 : ∀ i j k l, S i j k l + S j k i l + S k i j l = 0) (u : Fin 16 → ℝ) :
    (Jac S u).transpose = Jac S u := by
  have ps := pair_symm h1 h2 h3
  ext l i
  simp only [hJ, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [ps l k j i, h1 j i l k, h2 i j l k]; ring

lemma kt_jac (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    (hK : ∀ i j k l, KT i j k l = (if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0))
    {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) :
    Jac KT u = 1 - Matrix.vecMulVec u u := by
  ext l i
  have e : ∀ j, ∑ k, u j * u k * KT i j k l =
      (if i = l then 1 else 0) * (u j * u j) - (if j = l then u j * u i else 0) := by
    intro j
    simp only [hK, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single j (fun k _ hk => by rw [if_neg (Ne.symm hk)]; ring) (by simp)]
      rw [if_pos rfl]; ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by rw [if_neg (Ne.symm hk)]; ring) (by simp)]
      rw [if_pos rfl]; split_ifs <;> ring
  simp only [hJ, Matrix.of_apply, e, Finset.sum_sub_distrib, ← Finset.mul_sum, hu, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.one_apply, eq_comm (a := i) (b := l)]

lemma trace_sq {E : Matrix (Fin 16) (Fin 16) ℝ} (h1 : E.transpose = E) (h2 : E * E = E) :
    E.trace = ∑ i, ∑ j, E i j * E i j := by
  conv_lhs => rw [← h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : E j i = E i j := by
    conv_lhs => rw [← h1]
    rfl
  rw [this]

lemma eq_zero_of_proj_trace_zero {E : Matrix (Fin 16) (Fin 16) ℝ} (h1 : E.transpose = E)
    (h2 : E * E = E) (ht : E.trace = 0) : E = 0 := by
  rw [trace_sq h1 h2] at ht
  ext i j
  have a1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (E i j)).1 ht i (Finset.mem_univ i)
  have a2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_self_nonneg (E i j)).1 a1 j (Finset.mem_univ j)
  exact mul_self_eq_zero.1 a2

/-- The projection complementary to a tangent projection inside the tangent space. -/
lemma compl {Q : Matrix (Fin 16) (Fin 16) ℝ} {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1)
    (h1 : Q.transpose = Q) (h2 : Q * Q = Q) (h3 : Q.mulVec u = 0) :
    (1 - Matrix.vecMulVec u u - Q).transpose = 1 - Matrix.vecMulVec u u - Q ∧
    (1 - Matrix.vecMulVec u u - Q) * (1 - Matrix.vecMulVec u u - Q) =
      1 - Matrix.vecMulVec u u - Q ∧
    (1 - Matrix.vecMulVec u u - Q).mulVec u = 0 ∧
    (1 - Matrix.vecMulVec u u - Q).trace = 16 - 1 - Q.trace := by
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
    norm_num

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

/-- An eigenprojection that is not zero gives a root of the characteristic polynomial. -/
lemma root {A Q : Matrix (Fin 16) (Fin 16) ℝ} {t : ℝ} (h : A * Q = t • Q) (hQ : Q ≠ 0) :
    A.charpoly.IsRoot t := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  by_contra hd
  have h1 : (Matrix.scalar (Fin 16) t - A) * Q = 0 := by
    rw [Matrix.sub_mul, h, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, sub_self]
  have h2 := congrArg (fun M => (Matrix.scalar (Fin 16) t - A)⁻¹ * M) h1
  simp only [Matrix.mul_zero] at h2
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hd)] at h2
  exact hQ h2

/-- From the normalized tensor back to the original one. -/
lemma back (hC : H1) {R R1 : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {P : Polynomial ℝ} {p q : ℝ}
    (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    (h1 : ∀ i j k l, R1 i j k l = -R1 j i k l) (h2 : ∀ i j k l, R1 i j k l = -R1 i j l k)
    (h3 : ∀ i j k l, R1 i j k l + R1 j k i l + R1 k i j l = 0)
    (hF : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      Jac R1 u * Jac R1 u = Jac R1 u ∧ (Jac R1 u).trace = 7)
    (hR : ∀ i j k l, R i j k l = p * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) + q * R1 i j k l)
    (r1 : P.IsRoot (p + q)) (r2 : P.IsRoot p) :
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
        b * ∑ s, (S s i l * S s j k - S s j l * S s i k)) := by
  simp only [hJ] at hF
  rcases hC R1 h1 h2 h3 hF with ⟨J, j1, j2, j3, j4⟩ | ⟨J, j1, j2, j3, j4⟩ | ⟨S, s1, s2, s3, s4⟩
  · refine Or.inl ⟨7, p, fun _ => q / 3, J, j1, j2, j3, fun i j k l => ?_⟩
    rw [hR, j4, ← Finset.mul_sum]; ring
  · refine Or.inl ⟨8, p + q, fun _ => -(q / 3), J, j1, j2, j3, fun i j k l => ?_⟩
    rw [hR, j4, ← Finset.mul_sum]; ring
  · refine Or.inr ⟨p + 2 * q / 3, q / 3, S, ?_, ?_, s1, s2, s3, fun i j k l => ?_⟩
    · rw [show p + 2 * q / 3 + q / 3 = p + q by ring]; exact r1
    · rw [show p + 2 * q / 3 - 2 * (q / 3) = p by ring]; exact r2
    · rw [hR, s4]; ring

end Tools

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1.H1 := by
  intro hC hM R P a ν h1 h2 h3 hP hν hrk
  by_cases h : ∃ c : ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
        a • (1 - Matrix.vecMulVec u u)) *
          ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
        a • (1 - Matrix.vecMulVec u u)) =
        c • ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
        a • (1 - Matrix.vecMulVec u u))
  swap
  · refine Or.inl (hM R P a ν h1 h2 h3 hP hν hrk fun c => ?_)
    by_contra hc
    refine h ⟨c, fun u hu => ?_⟩
    by_contra hcu
    exact hc ⟨u, hu, hcu⟩
  obtain ⟨c, hc⟩ := h
  obtain ⟨Jac, hJ⟩ : ∃ Jac : (Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) → (Fin 16 → ℝ) →
      Matrix (Fin 16) (Fin 16) ℝ, ∀ S u, Jac S u =
      Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l := ⟨_, fun _ _ => rfl⟩
  obtain ⟨KT, hK⟩ : ∃ KT : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ i j k l, KT i j k l =
      (if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0) := ⟨_, fun _ _ _ _ => rfl⟩
  simp only [← hJ] at hc hP hrk
  have k1 : ∀ i j k l, KT i j k l = -KT j i k l := fun i j k l => by simp only [hK]; ring
  have k2 : ∀ i j k l, KT i j k l = -KT i j l k := fun i j k l => by simp only [hK]; ring
  have k3 : ∀ i j k l, KT i j k l + KT j k i l + KT k i j l = 0 := fun i j k l => by
    simp only [hK, eq_comm (a := k) (b := i), eq_comm (a := j) (b := i), eq_comm (a := k) (b := j)]
    ring
  have hKu : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (1 - Matrix.vecMulVec u u).mulVec u = 0 := by
    intro u hu
    rw [← kt_jac hJ hK hu, hJ]
    exact jac_self k1 u
  have hMs : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Jac R u - a • (1 - Matrix.vecMulVec u u)).transpose =
        Jac R u - a • (1 - Matrix.vecMulVec u u) := by
    intro u hu
    rw [← kt_jac hJ hK hu, Matrix.transpose_sub, Matrix.transpose_smul, jac_symm hJ h1 h2 h3,
      jac_symm hJ k1 k2 k3]
  have hMu : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Jac R u - a • (1 - Matrix.vecMulVec u u)).mulVec u = 0 := by
    intro u hu
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hKu u hu, hJ, jac_self h1 u, smul_zero, sub_zero]
  obtain ⟨e, he⟩ : ∃ e : Fin 16 → ℝ, ∑ i, e i * e i = 1 :=
    ⟨Pi.single 0 1, by simp [Pi.single_apply]⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    have a1 := hc e he
    rw [zero_smul] at a1
    have a2 : Jac R e - a • (1 - Matrix.vecMulVec e e) = 0 := by
      ext i j
      have a3 := congrFun (congrFun a1 i) i
      rw [Matrix.mul_apply] at a3
      have a4 : ∀ j, (Jac R e - a • (1 - Matrix.vecMulVec e e)) j i =
          (Jac R e - a • (1 - Matrix.vecMulVec e e)) i j := fun j =>
        congrFun (congrFun (hMs e he) i) j
      simp only [a4, Matrix.zero_apply] at a3
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_self_nonneg _).1 a3 j (Finset.mem_univ j))
    have a5 := hrk e he
    rw [a2, Matrix.rank_zero] at a5
    omega
  -- the normalized projection
  obtain ⟨F, hF⟩ : ∃ F : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ, ∀ u, F u =
      c⁻¹ • (Jac R u - a • (1 - Matrix.vecMulVec u u)) := ⟨_, fun _ => rfl⟩
  have hMF : ∀ u, Jac R u - a • (1 - Matrix.vecMulVec u u) = c • F u := fun u => by
    rw [hF, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have f1 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (F u).transpose = F u := fun u hu => by
    rw [hF, Matrix.transpose_smul, hMs u hu]
  have f2 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → F u * F u = F u := fun u hu => by
    rw [hF, Matrix.smul_mul, Matrix.mul_smul, hc u hu, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc0, mul_one]
  have f3 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (F u).mulVec u = 0 := fun u hu => by
    rw [hF, Matrix.smul_mulVec, hMu u hu, smul_zero]
  have f4 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (F u).trace = ν := fun u hu => by
    rw [← rank_proj (f1 u hu) (f2 u hu), ← hrk u hu]
    congr 1
    refine le_antisymm ?_ ?_
    · have : F u = (Jac R u - a • (1 - Matrix.vecMulVec u u)) * (c⁻¹ • (1 : Matrix (Fin 16) (Fin 16) ℝ)) := by
        rw [Matrix.mul_smul, Matrix.mul_one, hF]
      rw [this]
      exact Matrix.rank_mul_le_left _ _
    · have : Jac R u - a • (1 - Matrix.vecMulVec u u) = F u * (c • (1 : Matrix (Fin 16) (Fin 16) ℝ)) := by
        rw [Matrix.mul_smul, Matrix.mul_one, hMF]
      rw [this]
      exact Matrix.rank_mul_le_left _ _
  -- roots
  have hPF : (1 - Matrix.vecMulVec e e) * F e = F e := by
    have : Matrix.vecMulVec e e * F e = 0 := by
      rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, f1 e he, f3 e he, Matrix.vecMulVec_zero]
    rw [Matrix.sub_mul, this, Matrix.one_mul, sub_zero]
  have hJe : Jac R e = a • (1 - Matrix.vecMulVec e e) + c • F e := by rw [← hMF]; abel
  obtain ⟨g1, g2, g3, g4⟩ := compl he (f1 e he) (f2 e he) (f3 e he)
  have hν' : (ν : ℝ) = 7 ∨ (ν : ℝ) = 8 := by
    rcases hν with h | h <;> rw [h] <;> norm_num
  have r1 : P.IsRoot (a + c) := by
    rw [← hP e he]
    refine root (Q := F e) ?_ fun h0 => ?_
    · rw [hJe, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hPF, f2 e he, add_smul]
    · have := f4 e he
      rw [h0, Matrix.trace_zero] at this
      rcases hν' with h | h <;> linarith
  have r2 : P.IsRoot a := by
    rw [← hP e he]
    refine root (Q := 1 - Matrix.vecMulVec e e - F e) ?_ fun h0 => ?_
    · have b1 : F e * (1 - Matrix.vecMulVec e e - F e) = 0 := by
        have := congrArg Matrix.transpose hPF
        rw [Matrix.transpose_mul, f1 e he, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.transpose_vecMulVec] at this
        rw [Matrix.mul_sub, this, f2 e he, sub_self]
      have b2 : (1 - Matrix.vecMulVec e e) * (1 - Matrix.vecMulVec e e - F e) =
          1 - Matrix.vecMulVec e e - F e := by
        have : (1 - Matrix.vecMulVec e e) = (1 - Matrix.vecMulVec e e - F e) + F e := by abel
        conv_lhs => rw [this]
        rw [Matrix.add_mul, add_sub_cancel_right, g2, b1, add_zero]
      rw [hJe, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, b1, b2, smul_zero, add_zero]
    · rw [h0, Matrix.trace_zero, f4 e he] at g4
      rcases hν' with h | h <;> rw [h] at g4 <;> norm_num at g4
  have lin : ∀ (x y : ℝ) (u : Fin 16 → ℝ), Jac (fun i j k l => x * KT i j k l + y * R i j k l) u =
      x • Jac KT u + y • Jac R u := by
    intro x y u
    ext l i
    simp only [hJ, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have sy : ∀ x y : ℝ, (∀ i j k l, x * KT i j k l + y * R i j k l = -(x * KT j i k l + y * R j i k l)) ∧
      (∀ i j k l, x * KT i j k l + y * R i j k l = -(x * KT i j l k + y * R i j l k)) ∧
      ∀ i j k l, (x * KT i j k l + y * R i j k l) + (x * KT j k i l + y * R j k i l) +
        (x * KT k i j l + y * R k i j l) = 0 := by
    intro x y
    refine ⟨fun i j k l => ?_, fun i j k l => ?_, fun i j k l => ?_⟩
    · rw [k1 i j, h1 i j]; ring
    · rw [k2 i j k l, h2 i j k l]; ring
    · linear_combination x * k3 i j k l + y * h3 i j k l
  rcases hν with rfl | rfl
  · obtain ⟨y1, y2, y3⟩ := sy (-(a * c⁻¹)) c⁻¹
    refine back hC (p := a) (q := c) hJ y1 y2 y3 (fun u hu => ?_) (fun i j k l => ?_) r1 r2
    · have : Jac (fun i j k l => -(a * c⁻¹) * KT i j k l + c⁻¹ * R i j k l) u = F u := by
        rw [lin, kt_jac hJ hK hu, hF]; module
      rw [this]
      exact ⟨f2 u hu, by rw [f4 u hu]; norm_num⟩
    · rw [← hK]; field_simp; ring
  · obtain ⟨y1, y2, y3⟩ := sy (1 + a * c⁻¹) (-c⁻¹)
    refine back hC (p := a + c) (q := -c) hJ y1 y2 y3 (fun u hu => ?_) (fun i j k l => ?_)
      (by rw [add_neg_cancel_right]; exact r2) r1
    · have : Jac (fun i j k l => (1 + a * c⁻¹) * KT i j k l + -c⁻¹ * R i j k l) u =
          1 - Matrix.vecMulVec u u - F u := by
        rw [lin, kt_jac hJ hK hu, hF]; module
      obtain ⟨g1, g2, g3, g4⟩ := compl hu (f1 u hu) (f2 u hu) (f3 u hu)
      rw [this]
      exact ⟨g2, by rw [g4, f4 u hu]; norm_num⟩
    · rw [← hK]; field_simp; ring

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1
