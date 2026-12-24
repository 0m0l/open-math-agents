import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-
Dimensions n >= 12, n % 4 = 0, n different from 16 (Nikolayevsky 2005): Jacobi decomposition of an
algebraic Osserman curvature tensor.

Proved here:
* the characteristic polynomial of the Jacobi operator stays constant on the unit sphere after the
  scalar tangent part a (1 - u u^T) is subtracted (rank-one deflation at the eigenvector u);
* the rest is again the Jacobi operator of an algebraic curvature tensor;
* the assembly of the bilinear rank-one tangent projections from orthonormal linear fields.

Remaining hypotheses:
* H1: multiplicity bound (topology of the tangent bundle of the sphere and the Adams theorem): one
  scalar a absorbs all but nu of the tangent eigenvalues, with 3 nu + 3 <= n and (nu+1)^2 < 4 n.
* H2: linear factorization: if the Jacobi operators of an algebraic curvature tensor have constant
  rank nu with 3 nu < n, then J(u) = M(u) L M(u)^T with M linear in u and L a fixed symmetric
  invertible matrix.
* H3: a factored operator field with constant spectrum and (nu+1)^2 < 4 n is a combination of
  rank-one fields (J_s u)(J_s u)^T with J_s skew-symmetric and J_s u orthonormal.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1

open scoped BigOperators

/-- Multiplicity bound for algebraic Osserman curvature tensors: after a scalar tangent part is
subtracted, the Jacobi operator has constant rank nu, and nu is small compared with n. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n % 4 = 0 → n ≠ 16 →
    ∀ (R : Fin n → Fin n → Fin n → Fin n → ℝ) (P : Polynomial ℝ),
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
    ∃ (a : ℝ) (ν : ℕ), 3 * ν + 3 ≤ n ∧ (ν + 1) ^ 2 < 4 * n ∧
      ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
        ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
          a • (1 - Matrix.vecMulVec u u)).rank = ν

/-- Linear factorization of Jacobi operators of small constant rank. -/
def H2 : Prop :=
  ∀ n ν : ℕ, 3 * ν + 1 ≤ n → ∀ R : Fin n → Fin n → Fin n → Fin n → ℝ,
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).rank = ν) →
    ∃ (L : Matrix (Fin ν) (Fin ν) ℝ) (M : Fin ν → Matrix (Fin n) (Fin n) ℝ),
      L.transpose = L ∧ IsUnit L.det ∧ ∀ u : Fin n → ℝ,
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
          ∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)

/-- A factored tangent operator field with constant spectrum is a combination of rank-one fields
which come from skew-symmetric linear maps with orthonormal values. -/
def H3 : Prop :=
  ∀ n ν : ℕ, (ν + 1) ^ 2 < 4 * n →
    ∀ (L : Matrix (Fin ν) (Fin ν) ℝ) (M : Fin ν → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ),
    L.transpose = L → IsUnit L.det →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).rank = ν) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).charpoly = P) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).mulVec u = 0) →
    ∃ (c : Fin ν → ℝ) (J : Fin ν → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s t (u : Fin n → ℝ), ∑ i, (J s).mulVec u i * (J t).mulVec u i =
        if s = t then ∑ i, u i * u i else 0) ∧
      ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
        (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)) =
          ∑ s, c s • Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u)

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

/-- Subtraction of the scalar tangent part keeps the characteristic polynomial constant. -/
lemma shift_charpoly {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hA : A.mulVec u = 0)
    (hB : B.mulVec v = 0) (h : A.charpoly = B.charpoly) (a : ℝ) :
    (A - a • (1 - Matrix.vecMulVec u u)).charpoly =
      (B - a • (1 - Matrix.vecMulVec v v)).charpoly := by
  have e : ∀ (C : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (x : ℝ),
      (C - a • (1 - Matrix.vecMulVec w w)).charpoly.eval x =
        (C - (-a) • Matrix.vecMulVec w w).charpoly.eval (x + a) := by
    intro C w x
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply]
      ring
    · simp [Matrix.scalar_apply, hij]
  refine poly_eq_of_ne (-a) fun x hx => ?_
  have hx0 : x + a ≠ 0 := fun h0 => hx (by linarith)
  rw [e, e]
  have h1 := deflate_eval A u hu 0 (-a) (by rw [hA, zero_smul]) (x + a) hx0
  have h2 := deflate_eval B v hv 0 (-a) (by rw [hB, zero_smul]) (x + a) hx0
  rw [h, ← h2] at h1
  exact mul_right_cancel₀ (by simpa using hx0) h1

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

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1.H4 := by
  intro hH1 hH2 hH3 n hn h4 h16 R P h1 h2 h3 hP
  obtain ⟨a, ν, hν1, hν2, hrk⟩ := hH1 n hn h4 h16 R P h1 h2 h3 hP
  obtain ⟨R', hR'⟩ : ∃ R' : Fin n → Fin n → Fin n → Fin n → ℝ, ∀ i j k l, R' i j k l =
      R i j k l - a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) := ⟨_, fun _ _ _ _ => rfl⟩
  have hJ : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R' i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) -
          a • (1 - Matrix.vecMulVec u u) := by
    intro u hu
    ext l i
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, hR', mul_sub, Finset.sum_sub_distrib]
    congr 1
    have e1 : ∑ j, ∑ k, u j * u k * (a * ((if i = l then (1 : ℝ) else 0) *
        (if j = k then 1 else 0))) = a * (if l = i then 1 else 0) := by
      have : ∀ j k, u j * u k * (a * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))) =
          if j = k then a * (if l = i then 1 else 0) * (u j * u k) else 0 := by
        intro j k
        simp only [eq_comm (a := i) (b := l)]
        split_ifs <;> ring
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, hu, mul_one]
    have e2 : ∑ j, ∑ k, u j * u k * (a * ((if j = l then (1 : ℝ) else 0) *
        (if i = k then 1 else 0))) = a * (u l * u i) := by
      have : ∀ j k, u j * u k * (a * ((if j = l then (1 : ℝ) else 0) * (if i = k then 1 else 0))) =
          if i = k then (if j = l then a * (u j * u k) else 0) else 0 := by
        intro j k
        split_ifs <;> ring
      simp only [this, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e1, e2]
  have r1 : ∀ i j k l, R' i j k l = -R' j i k l := by
    intro i j k l
    rw [hR', hR', h1 i j k l]
    ring
  have r2 : ∀ i j k l, R' i j k l = -R' i j l k := by
    intro i j k l
    rw [hR', hR', h2 i j k l]
    ring
  have r3 : ∀ i j k l, R' i j k l + R' j k i l + R' k i j l = 0 := by
    intro i j k l
    rw [hR', hR', hR']
    have := h3 i j k l
    simp only [eq_comm (a := k) (b := i), eq_comm (a := k) (b := j), eq_comm (a := j) (b := i)]
    linear_combination this
  obtain ⟨L, M, hL, hL', hLM⟩ := hH2 n ν (by omega) R' r1 r2 r3
    (fun u hu => by rw [hJ u hu]; exact hrk u hu)
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, ∑ i, e i * e i = 1 :=
    ⟨Pi.single ⟨0, by omega⟩ 1, by simp [Pi.single_apply]⟩
  obtain ⟨c, J, hJ1, hJ2, hJ3⟩ := hH3 n ν hν2 L M
    ((Matrix.of fun l i => ∑ j, ∑ k, e j * e k * R i j k l) -
          a • (1 - Matrix.vecMulVec e e)).charpoly hL hL'
    (fun u hu => by rw [← hLM, hJ u hu]; exact hrk u hu)
    (fun u hu => by
      rw [← hLM, hJ u hu]
      exact shift_charpoly _ _ u e hu he (jac_self h1 u) (jac_self h1 e)
        ((hP u hu).trans (hP e he).symm) a)
    (fun u _ => by rw [← hLM]; exact jac_self r1 u)
  have hB : ∀ s (u : Fin n → ℝ), (1 / 2 : ℝ) • (Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u) +
      Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u)) =
        Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
    intro s u
    rw [← two_smul ℝ, smul_smul]
    norm_num
  have hdot : ∀ s t (u : Fin n → ℝ), (J s).mulVec u ⬝ᵥ (J t).mulVec u =
      if s = t then ∑ i, u i * u i else 0 := hJ2
  refine ⟨ν, a, fun s => c s / 3, fun s x y => (1 / 2 : ℝ) •
    (Matrix.vecMulVec ((J s).mulVec x) ((J s).mulVec y) +
      Matrix.vecMulVec ((J s).mulVec y) ((J s).mulVec x)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s x y
    simp only
    rw [add_comm]
  · intro s r x y
    have : (fun i => r * x i) = r • x := rfl
    simp only [this, Matrix.mulVec_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
    rw [← smul_add, smul_comm]
  · intro s x y z
    have : (fun i => x i + y i) = x + y := rfl
    simp only [this, Matrix.mulVec_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add]
    module
  · intro s u _
    simp only [hB, Matrix.transpose_vecMulVec]
  · intro s u hu
    simp only [hB]
    rw [Matrix.vecMulVec_mul_vecMulVec, hdot, if_pos rfl, hu, one_smul]
  · intro s u _
    simp only [hB]
    rw [Matrix.vecMulVec_mulVec]
    have : (J s).mulVec u ⬝ᵥ u = 0 := by
      have h5 : (J s).mulVec u ⬝ᵥ u = -((J s).mulVec u ⬝ᵥ u) := by
        conv_lhs => rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ1 s,
          Matrix.neg_mulVec, neg_dotProduct]
      linarith
    rw [this]
    simp
  · intro s u hu
    simp only [hB]
    rw [Matrix.trace_vecMulVec, hdot, if_pos rfl, hu]
  · intro s t u hst _
    simp only [hB]
    rw [Matrix.vecMulVec_mul_vecMulVec, hdot, if_neg hst, zero_smul, Matrix.vecMulVec_zero]
  · intro u hu
    simp only [hB]
    have := hJ u hu
    rw [hLM, hJ3 u hu] at this
    have h3c : ∀ s, 3 * (c s / 3) = c s := fun s => by ring
    simp only [h3c]
    rw [this]
    abel

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1
