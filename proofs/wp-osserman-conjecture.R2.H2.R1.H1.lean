import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1
import Mathlib
section
namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H1_R1
open scoped BigOperators
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) →
    ¬ ∀ u, ∑ i, u i * u i = 1 → (Q u).trace = 1
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ r : ℕ, 2 ≤ r → 2 * r + 1 ≤ n →
    ∀ Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) →
    ¬ ∀ u, ∑ i, u i * u i = 1 → (Q u).trace = r
variable {n : ℕ}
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
lemma pair_symm {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin n) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 i l j k]
lemma of_scalar {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (K : ℝ)
    (hK : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 → ∀ i l, ∑ j, ∑ k, u j * u k * R i j k l =
      K * ((if i = l then 1 else 0) - u l * u i)) (i j k l : Fin n) :
    R i j k l = K * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) := by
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
end
section
namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H1_R1_H1
open Set MeasureTheory Filter Topology
open scoped Pointwise
variable {n : ℕ}
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) : Set (E n) := Metric.sphere (0 : E n) 1
lemma e3_finrank : Module.finrank ℝ (E n) = n := by
  simp
lemma e3_rank_gt_one (hn : 5 ≤ n) : (1 : Cardinal) < Module.rank ℝ (E n) := by
  rw [← Module.finrank_eq_rank, e3_finrank]
  exact_mod_cast (by omega : 1 < n)
lemma mem_S2_iff {u : E n} : u ∈ S n ↔ ‖u‖ = 1 := by
  simp
lemma isCompact_S2 : IsCompact (S n) := isCompact_sphere (0 : E n) 1
lemma isConnected_S2 (hn : 5 ≤ n) : IsConnected (S n) :=
  isConnected_sphere (e3_rank_gt_one hn) (0 : E n) zero_le_one
lemma e3_basis_det (L : (E n) →L[ℝ] (E n)) :
    L.det = (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap).det := by
  change LinearMap.det L.toLinearMap = _
  exact (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap).symm
open Polynomial in
lemma no_poly {P : ℝ[X]} {V ε : ℝ} (hn : Odd n) (hε : 0 < ε) (hV : V ≠ 0)
    (h : ∀ t : ℝ, |t| < ε → (P.eval t) ^ 2 = V ^ 2 * (1 + t ^ 2) ^ n) : False := by
  have hinf : (Set.Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
  have hP : P ^ 2 = C (V ^ 2) * (1 + X ^ 2) ^ n := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun t ht => ?_)
    have := h t (abs_lt.mpr ht)
    simpa using this
  have h1 := congrArg (Polynomial.map Complex.ofRealHom) hP
  have hI : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
    rw [← C_mul, Complex.I_mul_I]
    simp
  have hf : (1 + X ^ 2 : ℂ[X]) = (X - C Complex.I) * (X - C (-Complex.I)) := by
    rw [C_neg]
    linear_combination hI
  have hV' : ((V : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hV)
  have h2 : (P.map Complex.ofRealHom) ^ 2 =
      C ((V : ℂ) ^ 2) * ((X - C Complex.I) * (X - C (-Complex.I))) ^ n := by
    rw [← hf]
    simpa using h1
  have hne : (X - C Complex.I) * (X - C (-Complex.I)) ≠ (0 : ℂ[X]) :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hII : Complex.I ≠ -Complex.I := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have h3 := congrArg (fun q : ℂ[X] => q.roots.count Complex.I) h2
  simp only [Polynomial.roots_pow, Polynomial.roots_C_mul _ hV', Polynomial.roots_mul hne,
    Polynomial.roots_X_sub_C, Multiset.count_nsmul, Multiset.count_add,
    Multiset.count_singleton_self, Multiset.count_singleton, if_neg hII] at h3
  rcases hn with ⟨m, hm⟩
  omega
open Polynomial in
lemma det_interp (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (1 + t • M).det = ∑ i : Fin (n + 1), (1 + ((i : ℕ) : ℝ) • M).det *
      (Lagrange.basis Finset.univ (fun i : Fin (n + 1) => ((i : ℕ) : ℝ)) i).eval t := by
  let f : ℝ[X] := ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C).det
  have hf : ∀ s : ℝ, f.eval s = (1 + s • M).det := by
    intro s
    change (Polynomial.evalRingHom s) f = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    have h1 : eval s ((1 : Matrix (Fin n) (Fin n) ℝ[X]) i j) =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    simp [Matrix.map_apply]
    rw [h1]
    ring
  have hdeg : f.natDegree ≤ n := by
    have := Polynomial.natDegree_det_X_add_C_le M 1
    rwa [Fintype.card_fin] at this
  have hinj : Set.InjOn (fun i : Fin (n + 1) => ((i : ℕ) : ℝ))
      ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
    intro i _ j _ hij
    have h0 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := hij
    exact Fin.ext (Nat.cast_injective h0)
  have hlt : f.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hint := Lagrange.eq_interpolate hinj hlt
  rw [← hf t]
  conv_lhs => rw [hint]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, hf]
lemma smooth_tangent_field_of_continuous (hn : 5 ≤ n)
    (v : (E n) → (E n))
    (hv_cont : ContinuousOn v (S n))
    (hv_orth : ∀ u ∈ (S n), inner ℝ u (v u) = 0)
    (hv_norm : ∀ u ∈ (S n), ‖v u‖ = 1) :
    ∃ W : (E n) → (E n),
      (∀ x : (E n), x ≠ 0 → ContDiffAt ℝ 1 W x) ∧
      (∀ x : (E n), x ≠ 0 → inner ℝ x (W x) = 0) ∧
      (∀ x : (E n), x ≠ 0 → ‖W x‖ = ‖x‖) := by
  have : CompactSpace (S n) := isCompact_iff_compactSpace.mp isCompact_S2
  let SmoothSubalg : Subalgebra ℝ C((S n), ℝ) := {
    carrier := {g : C((S n), ℝ) | ∃ F : (E n) → ℝ, ContDiff ℝ ⊤ F ∧ ∀ u : (S n), F u.1 = g u}
    mul_mem' := by
      rintro _ _ ⟨F, hF, rfl_F⟩ ⟨G, hG, rfl_G⟩
      exact ⟨fun x => F x * G x, hF.mul hG, fun u => by simp [rfl_F u, rfl_G u]⟩
    one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
    add_mem' := by
      rintro _ _ ⟨F, hF, rfl_F⟩ ⟨G, hG, rfl_G⟩
      exact ⟨fun x => F x + G x, hF.add hG, fun u => by simp [rfl_F u, rfl_G u]⟩
    zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
    algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
  }
  have hsep : SmoothSubalg.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hex : ∃ i : Fin n, x.1 i ≠ y.1 i := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact hall i
    obtain ⟨i, hi⟩ := hex
    let gi : C((S n), ℝ) := ⟨fun u => u.1 i,
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous.comp continuous_subtype_val⟩
    refine ⟨gi, ⟨gi, ?_, rfl⟩, hi⟩
    exact ⟨fun z => (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ) z,
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).contDiff, fun _ => rfl⟩
  have hdense : SmoothSubalg.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints SmoothSubalg hsep
  have hn0 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ : (0 : ℝ) < 1 / (3 * n) := by positivity
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have happrox : ∀ i : Fin n, ∃ F : (E n) → ℝ, ContDiff ℝ ⊤ F ∧
      ∀ u ∈ (S n), |F u - (v u) i| < 1 / (3 * n) := by
    intro i
    let vi : C((S n), ℝ) := ⟨fun u : (S n) => (v u.1) i,
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous.comp hv_cont.domRestrict⟩
    have hmem : vi ∈ closure (SmoothSubalg : Set C((S n), ℝ)) := by
      change vi ∈ (SmoothSubalg.topologicalClosure : Set C((S n), ℝ))
      rw [hdense]
      trivial
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨g, hg, hdist⟩ := hmem (1 / (3 * n)) hδ
    obtain ⟨F, hF, hFg⟩ := hg
    refine ⟨F, hF, fun u hu => ?_⟩
    have h1 : dist (vi ⟨u, hu⟩) (g ⟨u, hu⟩) ≤ dist vi g :=
      ContinuousMap.dist_apply_le_dist (f := vi) (g := g) (⟨u, hu⟩ : (S n))
    have h2 : dist (vi ⟨u, hu⟩) (g ⟨u, hu⟩) < 1 / (3 * n) := lt_of_le_of_lt h1 hdist
    rw [Real.dist_eq, abs_sub_comm] at h2
    have hvi : vi ⟨u, hu⟩ = (v u) i := rfl
    rwa [hvi, ← hFg ⟨u, hu⟩] at h2
  choose F hF_cd hF_close using happrox
  let Fvec : (E n) → (E n) := fun x => ∑ i : Fin n, F i x • EuclideanSpace.single i (1 : ℝ)
  have hFvec_cd : ContDiff ℝ ⊤ Fvec := by
    refine ContDiff.sum fun i _ => (hF_cd i).smul contDiff_const
  have hFvec_coord : ∀ x i, (Fvec x) i = F i x := by
    intro x i
    simp [Fvec, Finset.sum_apply, Pi.single_apply]
  have hFvec_close : ∀ u ∈ (S n), ‖Fvec u - v u‖ < 1 / 3 := by
    intro u hu
    have hsq : ‖Fvec u - v u‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin n, ‖(Fvec u - v u) i‖ ^ 2 < (1 / (3 * n) : ℝ) ^ 2 := by
        intro i
        rw [Real.norm_eq_abs, PiLp.sub_apply, hFvec_coord u i]
        have hlt := hF_close i u hu
        nlinarith [abs_nonneg (F i u - (v u) i)]
      calc ∑ i : Fin n, ‖(Fvec u - v u) i‖ ^ 2
          < ∑ _i : Fin n, (1 / (3 * n) : ℝ) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
        _ = n * (1 / (3 * n) : ℝ) ^ 2 := by simp
        _ = (1 / 9) * (1 / n) := by
          field_simp
          norm_num
        _ < (1 / 3 : ℝ) ^ 2 := by
          have : (1 : ℝ) / n < 1 := by
            rw [div_lt_one (by linarith)]
            linarith
          linarith
    nlinarith [norm_nonneg (Fvec u - v u)]
  let g : (E n) → (E n) := fun x => Fvec (‖x‖⁻¹ • x)
  let W0 : (E n) → (E n) := fun x => g x - (inner ℝ (g x) x / ‖x‖ ^ 2) • x
  let W : (E n) → (E n) := fun x => (‖x‖ / ‖W0 x‖) • W0 x
  have hW0_orth : ∀ x : (E n), x ≠ 0 → inner ℝ x (W0 x) = 0 := by
    intro x hx
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hxx : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    simp only [W0, inner_sub_right, real_inner_smul_right, hxx]
    rw [real_inner_comm (g x) x]
    field_simp [hnx]
    ring
  have hW0_ge : ∀ x : (E n), x ≠ 0 → 2 / 3 ≤ ‖W0 x‖ := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : (E n) := ‖x‖⁻¹ • x
    have hu : u ∈ (S n) := by
      rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx),
        inv_mul_cancel₀ hnx.ne']
    have hW0_eq : W0 x = Fvec u - inner ℝ (Fvec u) u • u := by
      have hg_u : g x = Fvec u := rfl
      have hx_eq : x = ‖x‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
      have hcoef : (inner ℝ (Fvec u) x / ‖x‖ ^ 2) • x = inner ℝ (Fvec u) u • u := by
        have h1 : inner ℝ (Fvec u) x = ‖x‖ * inner ℝ (Fvec u) u := by
          conv_lhs => rw [hx_eq]
          rw [real_inner_smul_right]
        calc (inner ℝ (Fvec u) x / ‖x‖ ^ 2) • x
            = (‖x‖ * inner ℝ (Fvec u) u / ‖x‖ ^ 2) • (‖x‖ • u) := by
              rw [h1]; congr 1
          _ = inner ℝ (Fvec u) u • u := by
              rw [smul_smul]
              congr 1
              field_simp [hnx.ne']
      simpa only [W0, hg_u] using congrArg (fun z => Fvec u - z) hcoef
    have hvu : inner ℝ (v u) u = 0 := by rw [real_inner_comm]; exact hv_orth u hu
    have hdiff : W0 x - v u = (Fvec u - v u) - inner ℝ (Fvec u - v u) u • u := by
      rw [hW0_eq, inner_sub_left, hvu, sub_zero]
      abel
    have hnu : ‖u‖ = 1 := mem_S2_iff.mp hu
    have hdiff_le : ‖W0 x - v u‖ ≤ ‖Fvec u - v u‖ := by
      have hsq : ‖W0 x - v u‖ ^ 2 ≤ ‖Fvec u - v u‖ ^ 2 := by
        rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hnu, mul_one,
          sq_abs, real_inner_smul_right]
        nlinarith [sq_nonneg (inner ℝ (Fvec u - v u) u)]
      nlinarith [norm_nonneg (W0 x - v u), norm_nonneg (Fvec u - v u)]
    have hlt : ‖W0 x - v u‖ < 1 / 3 := lt_of_le_of_lt hdiff_le (hFvec_close u hu)
    have htri : ‖v u‖ ≤ ‖W0 x‖ + ‖W0 x - v u‖ := by
      calc ‖v u‖ = ‖W0 x - (W0 x - v u)‖ := by abel_nf
        _ ≤ ‖W0 x‖ + ‖W0 x - v u‖ := norm_sub_le _ _
    rw [hv_norm u hu] at htri
    linarith
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x hx
    have hnorm_cd : ContDiffAt ℝ 1 (fun z : (E n) => ‖z‖) x :=
      contDiffAt_id.norm ℝ hx
    have hg_cd : ContDiffAt ℝ 1 g x := by
      have hinv : ContDiffAt ℝ 1 (fun z : (E n) => ‖z‖⁻¹ • z) x :=
        (hnorm_cd.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
      exact (hFvec_cd.contDiffAt.of_le (by simp)).comp x hinv
    have hW0_cd : ContDiffAt ℝ 1 W0 x := by
      have hden : (‖x‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      have hcoef : ContDiffAt ℝ 1 (fun z : (E n) => inner ℝ (g z) z / ‖z‖ ^ 2) x :=
        (hg_cd.inner ℝ contDiffAt_id).div (hnorm_cd.pow 2) hden
      exact hg_cd.sub (hcoef.smul contDiffAt_id)
    have hW0_ne : W0 x ≠ 0 := by
      intro h0
      have := hW0_ge x hx
      rw [h0, norm_zero] at this
      linarith
    have hW0_norm_cd : ContDiffAt ℝ 1 (fun z : (E n) => ‖W0 z‖) x :=
      hW0_cd.norm ℝ hW0_ne
    exact (hnorm_cd.div hW0_norm_cd (norm_ne_zero_iff.mpr hW0_ne)).smul hW0_cd
  · intro x hx
    simp only [W, real_inner_smul_right, hW0_orth x hx, mul_zero]
  · intro x hx
    have hW0_pos : 0 < ‖W0 x‖ := lt_of_lt_of_le (by norm_num) (hW0_ge x hx)
    simp only [W, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg x) hW0_pos.le)]
    exact div_mul_cancel₀ ‖x‖ hW0_pos.ne'
lemma isConnected_openShell (hn : 5 ≤ n) :
    IsConnected {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} := by
  let U : Set (E n) := {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  change IsConnected U
  have hprod : IsConnected (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ (S n)) :=
    (isConnected_Ioo (by norm_num : (1 / 2 : ℝ) < 1)).prod (isConnected_S2 hn)
  have himg : (fun p : ℝ × (E n) => p.1 • p.2) '' (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ (S n)) = U := by
    ext x
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, mem_S2_iff, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨r, u⟩, ⟨⟨hr1, hr2⟩, hu⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one]
      exact ⟨hr1, hr2⟩
    · rintro ⟨h1, h2⟩
      have hpos : 0 < ‖x‖ := by linarith
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · simp [smul_smul, mul_inv_cancel₀ hpos.ne']
  rw [← himg]
  exact hprod.image _ (continuous_fst.smul continuous_snd).continuousOn
lemma milnor_shell_props (hn : 5 ≤ n)
    {W : (E n) → (E n)}
    (hW_cd : ∀ x : (E n), x ≠ 0 → ContDiffAt ℝ 1 W x)
    (hW_orth : ∀ x : (E n), x ≠ 0 → inner ℝ x (W x) = 0)
    (hW_norm : ∀ x : (E n), x ≠ 0 → ‖W x‖ = ‖x‖) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, |t| < ε →
        Set.InjOn (fun x => x + t • W x) {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} ∧
        (fun x => x + t • W x) '' {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} =
          Real.sqrt (1 + t ^ 2) • {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} ∧
        ∀ x ∈ {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1},
          0 < (ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ W x).det := by
  let A : Set (E n) := {x : (E n) | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let A' : Set (E n) := {x : (E n) | (1 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let U : Set (E n) := {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  have hA'_nz : ∀ x ∈ A', x ≠ 0 := fun x hx h0 => by
    have := hx.1; rw [h0, norm_zero] at this; linarith
  have hA_sub_A' : A ⊆ A' := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : (E n)) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hA'_comp : IsCompact A' :=
    (isCompact_closedBall (0 : (E n)) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hW_cont_A : ContinuousOn W A := fun x hx =>
    (hW_cd x (hA'_nz x (hA_sub_A' hx))).continuousAt.continuousWithinAt
  have hDf_cont_nz : ContinuousOn (fun x => fderiv ℝ W x) {x : (E n) | x ≠ 0} := by
    have hcdOn : ContDiffOn ℝ 1 W {x : (E n) | x ≠ 0} :=
      fun x hx => (hW_cd x hx).contDiffWithinAt
    exact hcdOn.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  obtain ⟨M0, hM0⟩ := hA'_comp.exists_bound_of_continuousOn
    (hDf_cont_nz.mono fun x hx => hA'_nz x hx)
  let M : ℝ := max M0 1
  have hDf_le : ∀ x ∈ A', ‖fderiv ℝ W x‖ ≤ M := fun x hx =>
    (hM0 x hx).trans (le_max_left _ _)
  let L : ℝ := max M 8
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hM_le_L : M ≤ L := le_max_left _ _
  have hW_lip : ∀ x ∈ A, ∀ y ∈ A, ‖W x - W y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : ‖x - y‖ < 1 / 4
    · have hball_sub : Metric.closedBall x (1 / 4) ⊆ A' := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have h1 : ‖x‖ - ‖z - x‖ ≤ ‖z‖ := by
          have := norm_sub_norm_le x z
          rw [norm_sub_rev] at this
          linarith
        have h2 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
          have := norm_sub_norm_le z x
          linarith
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hconv : Convex ℝ (Metric.closedBall x (1 / 4)) := convex_closedBall x (1 / 4)
      have hbound := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := W) (f' := fderiv ℝ W) (C := M)
        (fun z hz => ((hW_cd z (hA'_nz z (hball_sub hz))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz => hDf_le z (hball_sub hz))
        (Metric.mem_closedBall_self (by norm_num))
        (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hxy.le)
      rw [norm_sub_rev, norm_sub_rev y x] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · push Not at hxy
      have hnx : ‖W x‖ ≤ 1 := by rw [hW_norm x (hA'_nz x (hA_sub_A' hx))]; exact hx.2
      have hny : ‖W y‖ ≤ 1 := by rw [hW_norm y (hA'_nz y (hA_sub_A' hy))]; exact hy.2
      have hle : ‖W x - W y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have h8 : 2 ≤ 8 * ‖x - y‖ := by linarith
      exact hle.trans (h8.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  let ε : ℝ := 1 / (2 * L)
  have hε_pos : 0 < ε := by positivity
  let f : ℝ → (E n) → (E n) := fun t x => x + t • W x
  let Df : ℝ → (E n) → ((E n) →L[ℝ] (E n)) := fun t x =>
    ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ W x
  have hf_norm : ∀ t (x : (E n)), x ≠ 0 → ‖f t x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
    intro t x hx
    have hsq : ‖f t x‖ ^ 2 = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_add_sq_real, real_inner_smul_right,
        hW_orth x hx, mul_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hW_norm x hx]
      ring
    have hnonneg : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := by positivity
    nlinarith [norm_nonneg (f t x)]
  have hf_inj : ∀ t, |t| < ε → Set.InjOn (f t) A := by
    intro t ht x hx y hy heq
    have hsum0 : (x - y) + t • (W x - W y) = 0 := by
      rw [smul_sub]
      calc (x - y) + (t • W x - t • W y) = (x + t • W x) - (y + t • W y) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hdiff : x - y = -(t • (W x - W y)) := eq_neg_of_add_eq_zero_left hsum0
    have hle : ‖x - y‖ ≤ |t| * L * ‖x - y‖ := by
      calc ‖x - y‖ = ‖-(t • (W x - W y))‖ := congrArg norm hdiff
        _ = |t| * ‖W x - W y‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hW_lip x hx y hy) (abs_nonneg t)
        _ = |t| * L * ‖x - y‖ := by ring
    have htL : |t| * L < 1 / 2 := by
      have : |t| * L < ε * L := mul_lt_mul_of_pos_right ht hL_pos
      have heL : ε * L = 1 / 2 := by dsimp only [ε]; field_simp [hL_pos.ne']
      linarith
    have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hf_strict : ∀ t x, x ≠ 0 → HasStrictFDerivAt (f t) (Df t x) x := by
    intro t x hx
    exact (hasStrictFDerivAt_id x).add
      (((hW_cd x hx).hasStrictFDerivAt (by simp)).const_smul t)
  have hDf_inj : ∀ t, |t| < ε → ∀ x ∈ A', Function.Injective (Df t x).toLinearMap := by
    intro t ht x hx
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h0 : w + t • fderiv ℝ W x w = 0 := hw
    have hw_eq : w = -(t • fderiv ℝ W x w) := eq_neg_of_add_eq_zero_left h0
    have hle : ‖w‖ ≤ |t| * M * ‖w‖ := by
      calc ‖w‖ = ‖-(t • fderiv ℝ W x w)‖ := congrArg norm hw_eq
        _ = |t| * ‖fderiv ℝ W x w‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (‖fderiv ℝ W x‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg t)
        _ ≤ |t| * (M * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hDf_le x hx) (norm_nonneg w)) (abs_nonneg t)
        _ = |t| * M * ‖w‖ := by ring
    have htM : |t| * M < 1 / 2 := by
      have h1 : |t| * M ≤ |t| * L := mul_le_mul_of_nonneg_left hM_le_L (abs_nonneg t)
      have h2 : |t| * L < ε * L := mul_lt_mul_of_pos_right ht hL_pos
      have heL : ε * L = 1 / 2 := by dsimp only [ε]; field_simp [hL_pos.ne']
      linarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  have hDf_surj : ∀ t, |t| < ε → ∀ x ∈ A', (Df t x).range = ⊤ := fun t ht x hx =>
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (hDf_inj t ht x hx))
  have hDf_det_pos : ∀ t, |t| < ε → ∀ x ∈ A', 0 < (Df t x).det := by
    intro t ht x hx
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let M0mat := LinearMap.toMatrix b b (fderiv ℝ W x).toLinearMap
    have hcont : Continuous (fun s : ℝ => (Df s x).det) := by
      have heq : (fun s : ℝ => (Df s x).det) =
          fun s => (1 + s • M0mat).det := by
        funext s
        rw [e3_basis_det (Df s x)]
        have h1 : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ (E n)).toLinearMap = 1 :=
          LinearMap.toMatrix_id b
        change (LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ (E n)).toLinearMap +
          s • (fderiv ℝ W x).toLinearMap)).det = (1 + s • M0mat).det
        rw [map_add, map_smul, h1]
      rw [heq]
      refine Continuous.matrix_det ?_
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous (fun s : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j + s * M0mat i j)
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hne : ∀ s, |s| < ε → (Df s x).det ≠ 0 := by
      intro s hs hdet0
      have hinj := hDf_inj s hs x hx
      let e := LinearEquiv.ofBijective (Df s x).toLinearMap
        ⟨hinj, LinearMap.surjective_of_injective hinj⟩
      have h1 : LinearMap.det (e.symm.toLinearMap.comp (Df s x).toLinearMap) = 1 := by
        change LinearMap.det (e.symm.toLinearMap.comp e.toLinearMap) = 1
        rw [e.symm_comp, LinearMap.det_id]
      rw [LinearMap.det_comp] at h1
      change LinearMap.det (Df s x).toLinearMap = 0 at hdet0
      rw [hdet0, mul_zero] at h1
      norm_num at h1
    by_contra hle
    push Not at hle
    have h0 : (Df 0 x).det = 1 := by
      have h1 : (Df 0 x).toLinearMap = LinearMap.id := by simp [Df]
      change LinearMap.det (Df 0 x).toLinearMap = 1
      rw [h1, LinearMap.det_id]
    have hzero : ∃ s ∈ Set.uIcc 0 t, (Df s x).det = 0 := by
      apply intermediate_value_uIcc hcont.continuousOn
      rw [h0]
      exact Set.mem_uIcc.mpr (Or.inr ⟨hle, zero_le_one⟩)
    obtain ⟨s, hs, hdet0⟩ := hzero
    have hs_abs : |s| < ε := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self t) ht)
      · rw [abs_of_nonpos h2]; have := neg_le_neg h1; linarith [neg_le_abs t]
    exact hne s hs_abs hdet0
  refine ⟨ε, hε_pos, fun t ht => ⟨(hf_inj t ht).mono hU_sub_A, ?_, fun x hx =>
    hDf_det_pos t ht x (hA_sub_A' (hU_sub_A hx))⟩⟩
  set r : ℝ := Real.sqrt (1 + t ^ 2) with hr_def
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrU_eq : r • U = {y : (E n) | r * (1 / 2) < ‖y‖ ∧ ‖y‖ < r * 1} := by
    ext y
    simp only [Set.mem_smul_set, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact ⟨mul_lt_mul_of_pos_left h1 hr_pos, mul_lt_mul_of_pos_left h2 hr_pos⟩
    · rintro ⟨h1, h2⟩
      refine ⟨r⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hr_pos.ne' y⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (lt_inv_mul_iff₀ hr_pos).mpr (by linarith)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (inv_mul_lt_iff₀ hr_pos).mpr (by linarith)
  have hsub : f t '' U ⊆ r • U := by
    rintro y ⟨x, hx, rfl⟩
    rw [hrU_eq, Set.mem_ofPred_eq, hf_norm t x (hA'_nz x (hA_sub_A' (hU_sub_A hx)))]
    exact ⟨mul_lt_mul_of_pos_left hx.1 hr_pos, mul_lt_mul_of_pos_left hx.2 hr_pos⟩
  have hopen : IsOpen (f t '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    have hmap := (hf_strict t x (hA'_nz x (hA_sub_A' (hU_sub_A hx)))).map_nhds_eq_of_surj
      (hDf_surj t ht x (hA_sub_A' (hU_sub_A hx)))
    rw [← hmap]
    exact Filter.image_mem_map (hU_open.mem_nhds hx)
  have hclosed_in : f t '' U = (f t '' A) ∩ (r • U) := by
    apply subset_antisymm
    · exact Set.subset_inter (Set.image_mono hU_sub_A) hsub
    · rintro y ⟨⟨x, hxA, rfl⟩, hyrU⟩
      rw [hrU_eq, Set.mem_ofPred_eq, hf_norm t x (hA'_nz x (hA_sub_A' hxA))] at hyrU
      exact ⟨x, ⟨lt_of_mul_lt_mul_left hyrU.1 hr_pos.le,
        lt_of_mul_lt_mul_left hyrU.2 hr_pos.le⟩, rfl⟩
  have hA_img_closed : IsClosed (f t '' A) := by
    have hcont : ContinuousOn (f t) A :=
      continuousOn_id.add (hW_cont_A.const_smul t)
    exact (hA_comp.image_of_continuousOn hcont).isClosed
  have hrU_conn : IsConnected (r • U) :=
    (isConnected_openShell hn).image (fun x => r • x) (continuousOn_id.const_smul r)
  have hne : (f t '' U).Nonempty := by
    let x0 : (E n) := (3 / 4 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
    have hx0 : x0 ∈ U := by
      simp only [U, Set.mem_ofPred_eq, x0, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single]
      norm_num
    exact ⟨f t x0, x0, hx0, rfl⟩
  have hcompl_open : IsOpen ((f t '' A)ᶜ) := hA_img_closed.isOpen_compl
  have hcov : r • U ⊆ (f t '' U) ∪ (f t '' A)ᶜ := by
    intro y hy
    by_cases hmem : y ∈ f t '' A
    · exact Or.inl (hclosed_in ▸ ⟨hmem, hy⟩)
    · exact Or.inr hmem
  have hnot_empty : ((r • U) ∩ (f t '' U)).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hsub hy, hy⟩
  have hleft : r • U ⊆ f t '' U := by
    intro y hy
    by_contra hy_not
    have hy_compl : y ∈ (f t '' A)ᶜ := (hcov hy).resolve_left hy_not
    obtain ⟨z, _, hzU, hzC⟩ :=
      hrU_conn.isPreconnected (f t '' U) (f t '' A)ᶜ hopen hcompl_open hcov hnot_empty
        ⟨y, hy, hy_compl⟩
    exact hzC (Set.image_mono hU_sub_A hzU)
  exact subset_antisymm hsub hleft
lemma hairy_ball (hn : 5 ≤ n) (ho : Odd n)
    (v : (E n) → (E n))
    (hv_cont : ContinuousOn v (S n))
    (hv_orth : ∀ u ∈ (S n), inner ℝ u (v u) = 0)
    (hv_norm : ∀ u ∈ (S n), ‖v u‖ = 1) :
    False := by
  obtain ⟨W, hW_cd, hW_orth, hW_norm⟩ :=
    smooth_tangent_field_of_continuous hn v hv_cont hv_orth hv_norm
  obtain ⟨ε, hε_pos, hprops⟩ := milnor_shell_props hn hW_cd hW_orth hW_norm
  let A : Set (E n) := {x : (E n) | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let U : Set (E n) := {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  have hA_nz : ∀ x ∈ A, x ≠ 0 := fun x hx h0 => by
    have := hx.1; rw [h0, norm_zero] at this; linarith
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : (E n)) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hDf_cont_nz : ContinuousOn (fun x => fderiv ℝ W x) {x : (E n) | x ≠ 0} := by
    have hcdOn : ContDiffOn ℝ 1 W {x : (E n) | x ≠ 0} :=
      fun x hx => (hW_cd x hx).contDiffWithinAt
    exact hcdOn.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  have hU_vol_pos : 0 < volume U := by
    let x0 : (E n) := (3 / 4 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
    have hx0 : x0 ∈ U := by
      simp only [U, Set.mem_ofPred_eq, x0, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single]
      norm_num
    exact hU_open.measure_pos volume ⟨x0, hx0⟩
  have hU_vol_lt_top : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => by
      show x ∈ Metric.closedBall (0 : (E n)) 1
      simp [Metric.mem_closedBall, hx.2.le]) measure_closedBall_lt_top
  let V : ℝ := (volume U).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hU_vol_pos.ne' hU_vol_lt_top.ne
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Mmat : (E n) → Matrix (Fin n) (Fin n) ℝ := fun x =>
    LinearMap.toMatrix b b (fderiv ℝ W x).toLinearMap
  have hMmat_cont : ContinuousOn Mmat A := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hproj : Continuous (fun T : (E n) →L[ℝ] (E n) =>
        LinearMap.toMatrix b b T.toLinearMap i j) := by
      have h1 : ∀ T : (E n) →L[ℝ] (E n), LinearMap.toMatrix b b T.toLinearMap i j =
          (T (EuclideanSpace.single j (1 : ℝ))) i := by
        intro T
        simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      simp_rw [h1]
      exact (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous.comp
        (ContinuousLinearMap.apply ℝ (E n) (EuclideanSpace.single j (1 : ℝ))).continuous
    exact hproj.comp_continuousOn (hDf_cont_nz.mono hA_nz)
  let c : Fin (n + 1) → (E n) → ℝ := fun i x => (1 + ((i : ℕ) : ℝ) • Mmat x).det
  let ℓ : Fin (n + 1) → Polynomial ℝ := fun i =>
    Lagrange.basis Finset.univ (fun i : Fin (n + 1) => ((i : ℕ) : ℝ)) i
  let Df : ℝ → (E n) → ((E n) →L[ℝ] (E n)) := fun t x =>
    ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ W x
  have hdet_poly : ∀ t x, (Df t x).det = ∑ i, c i x * (ℓ i).eval t := by
    intro t x
    rw [e3_basis_det (Df t x)]
    have hmat : LinearMap.toMatrix b b (Df t x).toLinearMap = 1 + t • Mmat x := by
      have h1 : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ (E n)).toLinearMap = 1 :=
        LinearMap.toMatrix_id b
      change LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ (E n)).toLinearMap +
        t • (fderiv ℝ W x).toLinearMap) = 1 + t • Mmat x
      rw [map_add, map_smul, h1]
    rw [hmat]
    exact det_interp (Mmat x) t
  have hint_c : ∀ g : (E n) → ℝ, ContinuousOn g A → IntegrableOn g U volume := fun g hg =>
    (hg.integrableOn_compact hA_comp).mono_set hU_sub_A
  have hint : ∀ i, IntegrableOn (c i) U volume := by
    intro i
    apply hint_c
    have hs : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => ((i : ℕ) : ℝ) • A :=
      continuous_const_smul _
    have hc : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => (1 + ((i : ℕ) : ℝ) • A).det :=
      (continuous_const.add hs).matrix_det
    exact hc.comp_continuousOn hMmat_cont
  let P : Polynomial ℝ := ∑ i, Polynomial.C (∫ x in U, c i x ∂volume) * ℓ i
  have hP : ∀ t, P.eval t = ∑ i, (∫ x in U, c i x ∂volume) * (ℓ i).eval t := by
    intro t
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have hpoly_eq : ∀ t : ℝ, |t| < ε →
      (P.eval t) ^ 2 = V ^ 2 * (1 + t ^ 2) ^ n := by
    intro t ht
    obtain ⟨hinj, himg, hdet_pos⟩ := hprops t ht
    set r : ℝ := Real.sqrt (1 + t ^ 2) with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hU_meas
      (f := fun x => x + t • W x) (f' := Df t)
      (fun x hx => ((hasStrictFDerivAt_id x).add
        (((hW_cd x (hA_nz x (hU_sub_A hx))).hasStrictFDerivAt (by simp)).const_smul t)).hasFDerivAt.hasFDerivWithinAt)
      hinj
      (fun _ => (1 : ℝ))
    have hLHS : ∫ _ in (fun x => x + t • W x) '' U, (1 : ℝ) ∂volume = r ^ n * V := by
      rw [himg, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Measure.addHaar_smul_of_nonneg volume hr_pos.le U, e3_finrank,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hRHS : ∫ x in U, |(Df t x).det| • (1 : ℝ) ∂volume =
        P.eval t := by
      have hcongr : Set.EqOn (fun x => |(Df t x).det| • (1 : ℝ))
          (fun x => ∑ i, c i x * (ℓ i).eval t) U := by
        intro x hx
        dsimp only
        rw [smul_eq_mul, mul_one, abs_of_pos (hdet_pos x hx), hdet_poly t x]
      rw [setIntegral_congr_fun hU_meas hcongr, hP,
        integral_finsetSum _ (fun i _ => (hint i).mul_const _)]
      exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
    have heq : P.eval t = r ^ n * V := by
      linarith [hcov, hLHS, hRHS]
    rw [heq, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  exact no_poly ho hε_pos hV_pos.ne' hpoly_eq
lemma line_field_lift (hn : 5 ≤ n) (ho : Odd n)
    (Q : (E n) → ((E n) →L[ℝ] (E n)))
    (hQ_cont : ContinuousOn Q (S n))
    (hQ_proj : ∀ u ∈ (S n), ∃ e : (E n), ‖e‖ = 1 ∧ inner ℝ u e = 0 ∧
      ∀ x : (E n), Q u x = inner ℝ e x • e) :
    False := by
  have hQ_idem : ∀ u ∈ (S n), ∀ x : (E n), Q u (Q u x) = Q u x := by
    intro u hu x
    obtain ⟨e, he, _, hQ⟩ := hQ_proj u hu
    rw [hQ, hQ, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    simp
  have hQ_orth : ∀ u ∈ (S n), ∀ x : (E n), inner ℝ u (Q u x) = 0 := by
    intro u hu x
    obtain ⟨e, _, hue, hQ⟩ := hQ_proj u hu
    rw [hQ, real_inner_smul_right, hue, mul_zero]
  have hunif : UniformContinuousOn Q (S n) :=
    isCompact_S2.uniformContinuousOn_of_continuous hQ_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / δ)
  have hM_pos : 0 < (M : ℝ) := lt_trans (by positivity) hM
  have hM_step : 8 / (M : ℝ) < δ :=
    (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀ hδ_pos).mp hM |>.trans_eq (mul_comm _ _))
  have hhemi : ∀ (p0 : (E n)), p0 ∈ (S n) →
      ∃ w : (E n) → (E n),
        ContinuousOn w {u ∈ (S n) | 0 ≤ inner ℝ u p0} ∧
        (∀ u ∈ (S n), 0 ≤ inner ℝ u p0 → ‖w u‖ = 1) ∧
        (∀ u ∈ (S n), 0 ≤ inner ℝ u p0 → Q u (w u) = w u) := by
    intro p0 hp0
    let H : Set (E n) := {u ∈ (S n) | 0 ≤ inner ℝ u p0}
    let raw : ℝ → (E n) → (E n) := fun t u => (1 - t) • p0 + t • u
    let γ : ℝ → (E n) → (E n) := fun t u => ‖raw t u‖⁻¹ • raw t u
    have hraw_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, 1 / 2 ≤ ‖raw t u‖ := by
      intro t ht u hu
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖raw t u‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1,
          mem_S2_iff.mp hp0, mem_S2_iff.mp hu.1, mul_one, mul_one]
        have hinner : inner ℝ ((1 - t) • p0) (t • u) = (1 - t) * t * inner ℝ u p0 := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm p0 u]
          ring
        rw [hinner]
        have h1 : 0 ≤ (1 - t) * t * inner ℝ u p0 := by
          have := hu.2; have := ht.1; have := ht.2; positivity
        nlinarith
      nlinarith [norm_nonneg (raw t u)]
    have hγ_S2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, γ t u ∈ (S n) := by
      intro t ht u hu
      have hpos : 0 < ‖raw t u‖ := lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu)
      rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hγ_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (γ t) H := by
      intro t ht
      have hrc : ContinuousOn (raw t) H :=
        continuousOn_const.add (continuousOn_id.const_smul t)
      exact ((continuous_norm.comp_continuousOn hrc).inv₀ fun u hu =>
        ne_of_gt (lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu))).smul hrc
    have hγ_step : ∀ j : ℕ, j < M → ∀ u ∈ H,
        dist (γ (((j + 1 : ℕ) : ℝ) / M) u) (γ ((j : ℝ) / M) u) < δ := by
      intro j hj u hu
      set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
      set t0 : ℝ := (j : ℝ) / M
      have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj.le)⟩
      have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
      set a := raw t1 u
      set b := raw t0 u
      have ha : 1 / 2 ≤ ‖a‖ := hraw_norm t1 ht1 u hu
      have hb : 1 / 2 ≤ ‖b‖ := hraw_norm t0 ht0 u hu
      have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (by norm_num) ha
      have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by norm_num) hb
      have hab : ‖a - b‖ ≤ 2 / (M : ℝ) := by
        have hdiff : a - b = (t1 - t0) • (u - p0) := by
          dsimp only [a, b, raw]; module
        have ht_diff : t1 - t0 = 1 / (M : ℝ) := by
          dsimp only [t1, t0]; push_cast; ring
        rw [hdiff, ht_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hM_pos)]
        have hup : ‖u - p0‖ ≤ 2 := (norm_sub_le u p0).trans
          (by rw [mem_S2_iff.mp hu.1, mem_S2_iff.mp hp0]; norm_num)
        calc (1 / (M : ℝ)) * ‖u - p0‖ ≤ (1 / (M : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left hup (by positivity)
          _ = 2 / (M : ℝ) := by ring
      have hnorm_diff : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 4 * ‖a - b‖ := by
        have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
            ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by module
        rw [hsplit]
        have h1 : ‖‖a‖⁻¹ • (a - b)‖ ≤ 2 * ‖a - b‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
          have : ‖a‖⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ ha_pos (by norm_num)]; linarith
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ 2 * ‖a - b‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hsub : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
            field_simp [ha_pos.ne', hb_pos.ne']
          rw [hsub, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
          have hcancel : |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
            field_simp [ha_pos.ne', hb_pos.ne']
          rw [hcancel]
          have htri : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
          have hinv : 1 / ‖a‖ ≤ 2 := by
            rw [div_le_iff₀ ha_pos]; linarith
          calc |‖b‖ - ‖a‖| / ‖a‖ = (1 / ‖a‖) * |‖b‖ - ‖a‖| := by ring
            _ ≤ 2 * ‖a - b‖ := mul_le_mul hinv htri (abs_nonneg _) (by norm_num)
        exact (norm_add_le _ _).trans (by linarith)
      rw [dist_eq_norm]
      calc ‖γ t1 u - γ t0 u‖ ≤ 4 * ‖a - b‖ := hnorm_diff
        _ ≤ 4 * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left hab (by norm_num)
        _ = 8 / (M : ℝ) := by ring
        _ < δ := hM_step
    obtain ⟨e0, he0_norm, _, he0_Q⟩ := hQ_proj p0 hp0
    have hstep : ∀ j : ℕ, j ≤ M →
        ∃ w : (E n) → (E n),
          ContinuousOn w H ∧
          (∀ u ∈ H, ‖w u‖ = 1) ∧
          (∀ u ∈ H, Q (γ ((j : ℝ) / M) u) (w u) = w u) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨fun _ => e0, continuousOn_const, fun _ _ => he0_norm, fun u _ => ?_⟩
        have hγ0 : γ 0 u = p0 := by
          simp [γ, raw, mem_S2_iff.mp hp0]
        rw [Nat.cast_zero, zero_div, hγ0, he0_Q, real_inner_self_eq_norm_sq, he0_norm]
        simp
      | succ j ih =>
        intro hj
        obtain ⟨wj, hwj_cont, hwj_norm, hwj_fix⟩ := ih (Nat.le_of_succ_le hj)
        set t0 : ℝ := (j : ℝ) / M
        set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
        have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast (Nat.le_of_succ_le hj))⟩
        have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
        let raw_w : (E n) → (E n) := fun u => Q (γ t1 u) (wj u)
        have hraw_w_ge : ∀ u ∈ H, 1 / 2 < ‖raw_w u‖ := by
          intro u hu
          have hdist_Q : ‖Q (γ t1 u) - Q (γ t0 u)‖ < 1 / 2 := by
            rw [← dist_eq_norm]
            exact hδ _ (hγ_S2 t1 ht1 u hu) _ (hγ_S2 t0 ht0 u hu) (hγ_step j hj u hu)
          have hsub : ‖raw_w u - wj u‖ < 1 / 2 := by
            have heq : raw_w u - wj u = (Q (γ t1 u) - Q (γ t0 u)) (wj u) := by
              simp [raw_w, hwj_fix u hu]
            rw [heq]
            calc ‖(Q (γ t1 u) - Q (γ t0 u)) (wj u)‖
                ≤ ‖Q (γ t1 u) - Q (γ t0 u)‖ * ‖wj u‖ := ContinuousLinearMap.le_opNorm _ _
              _ = ‖Q (γ t1 u) - Q (γ t0 u)‖ := by rw [hwj_norm u hu, mul_one]
              _ < 1 / 2 := hdist_Q
          have htri : ‖wj u‖ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := by
            calc ‖wj u‖ = ‖raw_w u - (raw_w u - wj u)‖ := by abel_nf
              _ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := norm_sub_le _ _
          rw [hwj_norm u hu] at htri
          linarith
        let wnext : (E n) → (E n) := fun u => ‖raw_w u‖⁻¹ • raw_w u
        have hraw_w_cont : ContinuousOn raw_w H :=
          (hQ_cont.comp (hγ_cont t1 ht1) (fun u hu => hγ_S2 t1 ht1 u hu)).clm_apply hwj_cont
        refine ⟨wnext, ?_, ?_, ?_⟩
        · exact ((continuous_norm.comp_continuousOn hraw_w_cont).inv₀ fun u hu =>
            ne_of_gt (lt_trans (by norm_num) (hraw_w_ge u hu))).smul hraw_w_cont
        · intro u hu
          have hpos : 0 < ‖raw_w u‖ := lt_trans (by norm_num) (hraw_w_ge u hu)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        · intro u hu
          simp only [wnext, raw_w, map_smul, hQ_idem _ (hγ_S2 t1 ht1 u hu)]
    obtain ⟨wM, hwM_cont, hwM_norm, hwM_fix⟩ := hstep M le_rfl
    have hγ1 : ∀ u ∈ H, γ ((M : ℝ) / M) u = u := by
      intro u hu
      rw [div_self hM_pos.ne']
      simp [γ, raw, mem_S2_iff.mp hu.1]
    refine ⟨wM, hwM_cont, fun u hu1 hu2 => hwM_norm u ⟨hu1, hu2⟩, fun u hu1 hu2 => ?_⟩
    simpa [hγ1 u ⟨hu1, hu2⟩] using hwM_fix u ⟨hu1, hu2⟩
  let e2 : (E n) := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have he2 : e2 ∈ (S n) := by simp [e2]
  have hne2 : -e2 ∈ (S n) := by simp [e2]
  obtain ⟨wp, hwp_cont, hwp_norm, hwp_fix⟩ := hhemi e2 he2
  obtain ⟨wm, hwm_cont, hwm_norm, hwm_fix⟩ := hhemi (-e2) hne2
  let Dp : Set (E n) := {u ∈ (S n) | 0 ≤ inner ℝ u e2}
  let Dm : Set (E n) := {u ∈ (S n) | 0 ≤ inner ℝ u (-e2)}
  let Eq : Set (E n) := {u ∈ (S n) | inner ℝ u e2 = 0}
  have hEq_conn : IsConnected Eq := by
    let K : Submodule ℝ (E n) := (ℝ ∙ e2)ᗮ
    have he0 : e2 ≠ 0 := by
      intro h0
      have := mem_S2_iff.1 he2
      rw [h0, norm_zero] at this
      norm_num at this
    have hfin : 1 < Module.finrank ℝ K := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e2)
      rw [finrank_span_singleton he0, e3_finrank] at h1
      change 1 < Module.finrank ℝ (ℝ ∙ e2)ᗮ
      omega
    have hr : (1 : Cardinal) < Module.rank ℝ K := by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast hfin
    have himg : (Subtype.val : K → (E n)) '' Metric.sphere (0 : K) 1 = Eq := by
      ext u
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨?_, Submodule.mem_orthogonal_singleton_iff_inner_left.1 x.2⟩
        rw [mem_S2_iff]
        simpa using hx
      · rintro ⟨hu1, hu2⟩
        refine ⟨⟨u, Submodule.mem_orthogonal_singleton_iff_inner_left.2 hu2⟩, ?_, rfl⟩
        rw [mem_S2_iff] at hu1
        simpa using hu1
    rw [← himg]
    exact (isConnected_sphere hr (0 : K) zero_le_one).image _ continuous_subtype_val.continuousOn
  let s : (E n) → ℝ := fun u => inner ℝ (wp u) (wm u)
  have hs_pm : ∀ u ∈ Eq, s u = 1 ∨ s u = -1 := by
    intro u hu
    obtain ⟨e, he_norm, _, hQe⟩ := hQ_proj u hu.1
    have h1 : wp u = inner ℝ e (wp u) • e := by
      have := hwp_fix u hu.1 (le_of_eq hu.2.symm)
      rw [hQe] at this; exact this.symm
    have h2 : wm u = inner ℝ e (wm u) • e := by
      have hu_neg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right, hu.2, neg_zero]
      have := hwm_fix u hu.1 hu_neg
      rw [hQe] at this; exact this.symm
    have ha : |inner ℝ e (wp u)| = 1 := by
      have := hwp_norm u hu.1 (le_of_eq hu.2.symm)
      rw [h1, norm_smul, Real.norm_eq_abs, he_norm, mul_one] at this; exact this
    have hb : |inner ℝ e (wm u)| = 1 := by
      have hu_neg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right, hu.2, neg_zero]
      have := hwm_norm u hu.1 hu_neg
      rw [h2, norm_smul, Real.norm_eq_abs, he_norm, mul_one] at this; exact this
    have hs_eq : s u = inner ℝ e (wp u) * inner ℝ e (wm u) := by
      dsimp only [s]
      conv_lhs => rw [h1, h2]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm]
      ring
    rw [hs_eq]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha with ha1 | ha1 <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hb with hb1 | hb1 <;>
    simp [ha1, hb1]
  have hs_cont : ContinuousOn s Eq :=
    (hwp_cont.mono fun u hu => ⟨hu.1, le_of_eq hu.2.symm⟩).inner
      (hwm_cont.mono fun u hu => ⟨hu.1, by rw [inner_neg_right, hu.2, neg_zero]⟩)
  have hs_const : (∀ u ∈ Eq, s u = 1) ∨ (∀ u ∈ Eq, s u = -1) := by
    have himg_conn := hEq_conn.image s hs_cont
    obtain ⟨u0, hu0⟩ := hEq_conn.nonempty
    rcases hs_pm u0 hu0 with h0 | h0
    · left
      intro u hu
      by_contra hne
      have hm1 : s u = -1 := (hs_pm u hu).resolve_left hne
      have h0mem : (0 : ℝ) ∈ s '' Eq :=
        himg_conn.isPreconnected.Icc_subset ⟨u, hu, rfl⟩ ⟨u0, hu0, rfl⟩
          ⟨by rw [hm1]; norm_num, by rw [h0]; norm_num⟩
      obtain ⟨w, hw, hsw⟩ := h0mem
      rcases hs_pm w hw with h1 | h1 <;> linarith
    · right
      intro u hu
      by_contra hne
      have hp1 : s u = 1 := (hs_pm u hu).resolve_right hne
      have h0mem : (0 : ℝ) ∈ s '' Eq :=
        himg_conn.isPreconnected.Icc_subset ⟨u0, hu0, rfl⟩ ⟨u, hu, rfl⟩
          ⟨by rw [h0]; norm_num, by rw [hp1]; norm_num⟩
      obtain ⟨w, hw, hsw⟩ := h0mem
      rcases hs_pm w hw with h1 | h1 <;> linarith
  obtain ⟨σ, hσ_abs, hagree⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ u ∈ Eq, wp u = σ • wm u := by
    rcases hs_const with hpos | hneg
    · refine ⟨1, by norm_num, fun u hu => ?_⟩
      rw [one_smul]
      have hsq : ‖wp u - wm u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hwp_norm u hu.1 (le_of_eq hu.2.symm),
          hwm_norm u hu.1 (by rw [inner_neg_right, hu.2, neg_zero]),
          show inner ℝ (wp u) (wm u) = 1 from hpos u hu]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (wp u - wm u)]))
    · refine ⟨-1, by norm_num, fun u hu => ?_⟩
      rw [neg_one_smul]
      have hsq : ‖wp u + wm u‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hwp_norm u hu.1 (le_of_eq hu.2.symm),
          hwm_norm u hu.1 (by rw [inner_neg_right, hu.2, neg_zero]),
          show inner ℝ (wp u) (wm u) = -1 from hneg u hu]
        ring
      exact eq_neg_of_add_eq_zero_left
        (norm_eq_zero.mp (by nlinarith [norm_nonneg (wp u + wm u)]))
  let v : (E n) → (E n) := fun u => if 0 ≤ inner ℝ u e2 then wp u else σ • wm u
  have hv_Dp : Set.EqOn v wp Dp := fun u hu => by simp [v, hu.2]
  have hv_Dm : Set.EqOn v (fun u => σ • wm u) Dm := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · have hle : inner ℝ u e2 ≤ 0 := by
        have := hu.2; rw [inner_neg_right] at this; linarith
      have heq : inner ℝ u e2 = 0 := le_antisymm hle h0
      simp only [v, h0, ite_true]
      exact hagree u ⟨hu.1, heq⟩
    · simp [v, h0]
  have hDp_closed : IsClosed Dp := by
    have hc : Continuous (fun u : (E n) => inner ℝ u e2) := by
      have heq : (fun u : (E n) => inner ℝ u e2) = ⇑(innerSL ℝ e2) :=
        funext fun u => (real_inner_comm u e2).symm
      rw [heq]
      exact (innerSL ℝ e2).continuous
    exact isCompact_S2.isClosed.inter (isClosed_le continuous_const hc)
  have hDm_closed : IsClosed Dm := by
    have hc : Continuous (fun u : (E n) => inner ℝ u (-e2)) := by
      have heq : (fun u : (E n) => inner ℝ u (-e2)) = ⇑(innerSL ℝ (-e2)) :=
        funext fun u => (real_inner_comm u (-e2)).symm
      rw [heq]
      exact (innerSL ℝ (-e2)).continuous
    exact isCompact_S2.isClosed.inter (isClosed_le continuous_const hc)
  have hS2_union : Dp ∪ Dm = (S n) := by
    ext u
    simp only [Set.mem_union, Dp, Dm, Set.mem_ofPred_eq, inner_neg_right]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_total 0 (inner ℝ u e2) with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by linarith⟩
  have hv_cont : ContinuousOn v (S n) := by
    rw [← hS2_union]
    exact ContinuousOn.union_of_isClosed (hwp_cont.congr hv_Dp)
      ((hwm_cont.const_smul σ).congr hv_Dm) hDp_closed hDm_closed
  have hv_orth : ∀ u ∈ (S n), inner ℝ u (v u) = 0 := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · simp only [v, h0, ite_true]
      rw [← hwp_fix u hu h0]
      exact hQ_orth u hu _
    · simp only [v, h0, ite_false, real_inner_smul_right]
      have hneg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right]; linarith
      rw [← hwm_fix u hu hneg, hQ_orth u hu _, mul_zero]
  have hv_norm : ∀ u ∈ (S n), ‖v u‖ = 1 := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · simp only [v, h0, ite_true]
      exact hwp_norm u hu h0
    · simp only [v, h0, ite_false, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
      have hneg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right]; linarith
      exact hwm_norm u hu hneg
  exact hairy_ball hn ho v hv_cont hv_orth hv_norm
lemma trace_sq {F : Matrix (Fin n) (Fin n) ℝ} (h1 : F.transpose = F) (h2 : F * F = F) :
    F.trace = ∑ i, ∑ j, F i j * F i j := by
  conv_lhs => rw [← h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : F j i = F i j := by
    conv_lhs => rw [← h1]
    rfl
  rw [this]
lemma rank_one {Q : Matrix (Fin n) (Fin n) ℝ} (h1 : Q.transpose = Q) (h2 : Q * Q = Q)
    (h3 : Q.trace = 1) : ∃ e : Fin n → ℝ, dotProduct e e = 1 ∧ Q.mulVec e = e ∧
      Q = Matrix.vecMulVec e e := by
  obtain ⟨x, hx⟩ : ∃ x, Q.mulVec x ≠ 0 := by
    by_contra h
    push Not at h
    have : Q = 0 := Matrix.ext_of_mulVec_single fun i => by rw [h, Matrix.zero_mulVec]
    rw [this] at h3
    simp at h3
  set y := Q.mulVec x with hy
  have hQy : Q.mulVec y = y := by rw [hy, Matrix.mulVec_mulVec, h2]
  have hp : 0 < dotProduct y y := by
    refine lt_of_le_of_ne ?_ fun h0 => hx (dotProduct_self_eq_zero.1 h0.symm)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  let e : Fin n → ℝ := (Real.sqrt (dotProduct y y))⁻¹ • y
  have he : dotProduct e e = 1 := by
    simp only [e, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  have hQe : Q.mulVec e = e := by
    simp only [e, Matrix.mulVec_smul, hQy]
  have heQ : Matrix.vecMul e Q = e := by rw [← Matrix.mulVec_transpose, h1, hQe]
  refine ⟨e, he, hQe, ?_⟩
  have f1 : (Q - Matrix.vecMulVec e e).transpose = Q - Matrix.vecMulVec e e := by
    rw [Matrix.transpose_sub, h1]
    congr 1
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  have f2 : (Q - Matrix.vecMulVec e e) * (Q - Matrix.vecMulVec e e) = Q - Matrix.vecMulVec e e := by
    have a1 : Q * Matrix.vecMulVec e e = Matrix.vecMulVec e e := by
      rw [Matrix.mul_vecMulVec, hQe]
    have a2 : Matrix.vecMulVec e e * Q = Matrix.vecMulVec e e := by
      rw [Matrix.vecMulVec_mul, heQ]
    have a3 : Matrix.vecMulVec e e * Matrix.vecMulVec e e = Matrix.vecMulVec e e := by
      rw [Matrix.vecMulVec_mul_vecMulVec, he, one_smul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, h2, a1, a2, a3]
    abel
  have f3 := trace_sq f1 f2
  have f4 : (Matrix.vecMulVec e e).trace = 1 := by
    rw [← he]
    simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
  rw [Matrix.trace_sub, h3, f4, sub_self] at f3
  refine sub_eq_zero.1 ?_
  ext i j
  have a1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _)).1 f3.symm i (Finset.mem_univ i)
  have a2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_self_nonneg _)).1 a1 j (Finset.mem_univ j)
  exact mul_self_eq_zero.1 a2
lemma sphere_iff (u : E n) : u ∈ S n ↔ ∑ i, u i * u i = 1 := by
  rw [mem_S2_iff]
  have h := EuclideanSpace.norm_sq_eq u
  have h' : ∑ i, u i * u i = ‖u‖ ^ 2 := by
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [h']
  constructor
  · intro h1
    rw [h1, one_pow]
  · intro h1
    nlinarith [norm_nonneg u]
lemma inner_eq (u v : E n) : inner ℝ u v = dotProduct u.ofLp v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H1_R1_H1
open OMA.P_wp_osserman_conjecture_R2_H2_R1_H1_R1_H1 in
theorem sub_H1 : OMA.R_wp_osserman_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro n hn ho Q hc h1 h2 h3 h4
  let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (E n →L[ℝ] E n) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hTa : ∀ A x, (T A x).ofLp = A.mulVec x.ofLp := fun A x => by
    simp [T]
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  refine line_field_lift hn ho (fun u => T (Q u.ofLp)) ?_ ?_
  · refine hTc.comp_continuousOn (hc.comp (PiLp.continuous_ofLp 2 _).continuousOn ?_)
    intro u hu
    exact (sphere_iff u).1 hu
  · intro u hu
    have hu' := (sphere_iff u).1 hu
    obtain ⟨e, he, hQe, hQ⟩ := rank_one (h1 _ hu') (h2 _ hu') (h4 _ hu')
    refine ⟨WithLp.toLp 2 e, ?_, ?_, ?_⟩
    · rw [← mem_S2_iff, sphere_iff]
      exact he
    · rw [inner_eq]
      change dotProduct u.ofLp e = 0
      rw [← hQe, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h1 _ hu', h3 _ hu',
        zero_dotProduct]
    · intro x
      apply WithLp.ofLp_injective
      rw [hTa, inner_eq, hQ, Matrix.vecMulVec_mulVec]
      funext i
      simp [mul_comm]
end
section
namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H1_R1_H2
open Set MeasureTheory Filter Topology
open scoped Pointwise
variable {n : ℕ}
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) : Set (E n) := Metric.sphere (0 : E n) 1
lemma e3_finrank : Module.finrank ℝ (E n) = n := by
  simp
lemma e3_rank_gt_one (hn : 5 ≤ n) : (1 : Cardinal) < Module.rank ℝ (E n) := by
  rw [← Module.finrank_eq_rank, e3_finrank]
  exact_mod_cast (by omega : 1 < n)
lemma mem_S2_iff {u : E n} : u ∈ S n ↔ ‖u‖ = 1 := by
  simp
lemma isCompact_S2 : IsCompact (S n) := isCompact_sphere (0 : E n) 1
lemma isConnected_S2 (hn : 5 ≤ n) : IsConnected (S n) :=
  isConnected_sphere (e3_rank_gt_one hn) (0 : E n) zero_le_one
lemma e3_basis_det (L : (E n) →L[ℝ] (E n)) :
    L.det = (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap).det := by
  change LinearMap.det L.toLinearMap = _
  exact (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap).symm
open Polynomial in
lemma no_poly {P : ℝ[X]} {V ε : ℝ} (hn : Odd n) (hε : 0 < ε) (hV : V ≠ 0)
    (h : ∀ t : ℝ, |t| < ε → (P.eval t) ^ 2 = V ^ 2 * (1 + t ^ 2) ^ n) : False := by
  have hinf : (Set.Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
  have hP : P ^ 2 = C (V ^ 2) * (1 + X ^ 2) ^ n := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun t ht => ?_)
    have := h t (abs_lt.mpr ht)
    simpa using this
  have h1 := congrArg (Polynomial.map Complex.ofRealHom) hP
  have hI : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
    rw [← C_mul, Complex.I_mul_I]
    simp
  have hf : (1 + X ^ 2 : ℂ[X]) = (X - C Complex.I) * (X - C (-Complex.I)) := by
    rw [C_neg]
    linear_combination hI
  have hV' : ((V : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hV)
  have h2 : (P.map Complex.ofRealHom) ^ 2 =
      C ((V : ℂ) ^ 2) * ((X - C Complex.I) * (X - C (-Complex.I))) ^ n := by
    rw [← hf]
    simpa using h1
  have hne : (X - C Complex.I) * (X - C (-Complex.I)) ≠ (0 : ℂ[X]) :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hII : Complex.I ≠ -Complex.I := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have h3 := congrArg (fun q : ℂ[X] => q.roots.count Complex.I) h2
  simp only [Polynomial.roots_pow, Polynomial.roots_C_mul _ hV', Polynomial.roots_mul hne,
    Polynomial.roots_X_sub_C, Multiset.count_nsmul, Multiset.count_add,
    Multiset.count_singleton_self, Multiset.count_singleton, if_neg hII] at h3
  rcases hn with ⟨m, hm⟩
  omega
open Polynomial in
lemma det_interp (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (1 + t • M).det = ∑ i : Fin (n + 1), (1 + ((i : ℕ) : ℝ) • M).det *
      (Lagrange.basis Finset.univ (fun i : Fin (n + 1) => ((i : ℕ) : ℝ)) i).eval t := by
  let f : ℝ[X] := ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C).det
  have hf : ∀ s : ℝ, f.eval s = (1 + s • M).det := by
    intro s
    change (Polynomial.evalRingHom s) f = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    have h1 : eval s ((1 : Matrix (Fin n) (Fin n) ℝ[X]) i j) =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    simp [Matrix.map_apply]
    rw [h1]
    ring
  have hdeg : f.natDegree ≤ n := by
    have := Polynomial.natDegree_det_X_add_C_le M 1
    rwa [Fintype.card_fin] at this
  have hinj : Set.InjOn (fun i : Fin (n + 1) => ((i : ℕ) : ℝ))
      ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
    intro i _ j _ hij
    have h0 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := hij
    exact Fin.ext (Nat.cast_injective h0)
  have hlt : f.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hint := Lagrange.eq_interpolate hinj hlt
  rw [← hf t]
  conv_lhs => rw [hint]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, hf]
lemma smooth_tangent_field_of_continuous (hn : 5 ≤ n)
    (v : (E n) → (E n))
    (hv_cont : ContinuousOn v (S n))
    (hv_orth : ∀ u ∈ (S n), inner ℝ u (v u) = 0)
    (hv_norm : ∀ u ∈ (S n), ‖v u‖ = 1) :
    ∃ W : (E n) → (E n),
      (∀ x : (E n), x ≠ 0 → ContDiffAt ℝ 1 W x) ∧
      (∀ x : (E n), x ≠ 0 → inner ℝ x (W x) = 0) ∧
      (∀ x : (E n), x ≠ 0 → ‖W x‖ = ‖x‖) := by
  have : CompactSpace (S n) := isCompact_iff_compactSpace.mp isCompact_S2
  let SmoothSubalg : Subalgebra ℝ C((S n), ℝ) := {
    carrier := {g : C((S n), ℝ) | ∃ F : (E n) → ℝ, ContDiff ℝ ⊤ F ∧ ∀ u : (S n), F u.1 = g u}
    mul_mem' := by
      rintro _ _ ⟨F, hF, rfl_F⟩ ⟨G, hG, rfl_G⟩
      exact ⟨fun x => F x * G x, hF.mul hG, fun u => by simp [rfl_F u, rfl_G u]⟩
    one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
    add_mem' := by
      rintro _ _ ⟨F, hF, rfl_F⟩ ⟨G, hG, rfl_G⟩
      exact ⟨fun x => F x + G x, hF.add hG, fun u => by simp [rfl_F u, rfl_G u]⟩
    zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
    algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
  }
  have hsep : SmoothSubalg.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hex : ∃ i : Fin n, x.1 i ≠ y.1 i := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact hall i
    obtain ⟨i, hi⟩ := hex
    let gi : C((S n), ℝ) := ⟨fun u => u.1 i,
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous.comp continuous_subtype_val⟩
    refine ⟨gi, ⟨gi, ?_, rfl⟩, hi⟩
    exact ⟨fun z => (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ) z,
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).contDiff, fun _ => rfl⟩
  have hdense : SmoothSubalg.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints SmoothSubalg hsep
  have hn0 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ : (0 : ℝ) < 1 / (3 * n) := by positivity
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have happrox : ∀ i : Fin n, ∃ F : (E n) → ℝ, ContDiff ℝ ⊤ F ∧
      ∀ u ∈ (S n), |F u - (v u) i| < 1 / (3 * n) := by
    intro i
    let vi : C((S n), ℝ) := ⟨fun u : (S n) => (v u.1) i,
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous.comp hv_cont.domRestrict⟩
    have hmem : vi ∈ closure (SmoothSubalg : Set C((S n), ℝ)) := by
      change vi ∈ (SmoothSubalg.topologicalClosure : Set C((S n), ℝ))
      rw [hdense]
      trivial
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨g, hg, hdist⟩ := hmem (1 / (3 * n)) hδ
    obtain ⟨F, hF, hFg⟩ := hg
    refine ⟨F, hF, fun u hu => ?_⟩
    have h1 : dist (vi ⟨u, hu⟩) (g ⟨u, hu⟩) ≤ dist vi g :=
      ContinuousMap.dist_apply_le_dist (f := vi) (g := g) (⟨u, hu⟩ : (S n))
    have h2 : dist (vi ⟨u, hu⟩) (g ⟨u, hu⟩) < 1 / (3 * n) := lt_of_le_of_lt h1 hdist
    rw [Real.dist_eq, abs_sub_comm] at h2
    have hvi : vi ⟨u, hu⟩ = (v u) i := rfl
    rwa [hvi, ← hFg ⟨u, hu⟩] at h2
  choose F hF_cd hF_close using happrox
  let Fvec : (E n) → (E n) := fun x => ∑ i : Fin n, F i x • EuclideanSpace.single i (1 : ℝ)
  have hFvec_cd : ContDiff ℝ ⊤ Fvec := by
    refine ContDiff.sum fun i _ => (hF_cd i).smul contDiff_const
  have hFvec_coord : ∀ x i, (Fvec x) i = F i x := by
    intro x i
    simp [Fvec, Finset.sum_apply, Pi.single_apply]
  have hFvec_close : ∀ u ∈ (S n), ‖Fvec u - v u‖ < 1 / 3 := by
    intro u hu
    have hsq : ‖Fvec u - v u‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin n, ‖(Fvec u - v u) i‖ ^ 2 < (1 / (3 * n) : ℝ) ^ 2 := by
        intro i
        rw [Real.norm_eq_abs, PiLp.sub_apply, hFvec_coord u i]
        have hlt := hF_close i u hu
        nlinarith [abs_nonneg (F i u - (v u) i)]
      calc ∑ i : Fin n, ‖(Fvec u - v u) i‖ ^ 2
          < ∑ _i : Fin n, (1 / (3 * n) : ℝ) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
        _ = n * (1 / (3 * n) : ℝ) ^ 2 := by simp
        _ = (1 / 9) * (1 / n) := by
          field_simp
          norm_num
        _ < (1 / 3 : ℝ) ^ 2 := by
          have : (1 : ℝ) / n < 1 := by
            rw [div_lt_one (by linarith)]
            linarith
          linarith
    nlinarith [norm_nonneg (Fvec u - v u)]
  let g : (E n) → (E n) := fun x => Fvec (‖x‖⁻¹ • x)
  let W0 : (E n) → (E n) := fun x => g x - (inner ℝ (g x) x / ‖x‖ ^ 2) • x
  let W : (E n) → (E n) := fun x => (‖x‖ / ‖W0 x‖) • W0 x
  have hW0_orth : ∀ x : (E n), x ≠ 0 → inner ℝ x (W0 x) = 0 := by
    intro x hx
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hxx : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    simp only [W0, inner_sub_right, real_inner_smul_right, hxx]
    rw [real_inner_comm (g x) x]
    field_simp [hnx]
    ring
  have hW0_ge : ∀ x : (E n), x ≠ 0 → 2 / 3 ≤ ‖W0 x‖ := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : (E n) := ‖x‖⁻¹ • x
    have hu : u ∈ (S n) := by
      rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx),
        inv_mul_cancel₀ hnx.ne']
    have hW0_eq : W0 x = Fvec u - inner ℝ (Fvec u) u • u := by
      have hg_u : g x = Fvec u := rfl
      have hx_eq : x = ‖x‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
      have hcoef : (inner ℝ (Fvec u) x / ‖x‖ ^ 2) • x = inner ℝ (Fvec u) u • u := by
        have h1 : inner ℝ (Fvec u) x = ‖x‖ * inner ℝ (Fvec u) u := by
          conv_lhs => rw [hx_eq]
          rw [real_inner_smul_right]
        calc (inner ℝ (Fvec u) x / ‖x‖ ^ 2) • x
            = (‖x‖ * inner ℝ (Fvec u) u / ‖x‖ ^ 2) • (‖x‖ • u) := by
              rw [h1]; congr 1
          _ = inner ℝ (Fvec u) u • u := by
              rw [smul_smul]
              congr 1
              field_simp [hnx.ne']
      simpa only [W0, hg_u] using congrArg (fun z => Fvec u - z) hcoef
    have hvu : inner ℝ (v u) u = 0 := by rw [real_inner_comm]; exact hv_orth u hu
    have hdiff : W0 x - v u = (Fvec u - v u) - inner ℝ (Fvec u - v u) u • u := by
      rw [hW0_eq, inner_sub_left, hvu, sub_zero]
      abel
    have hnu : ‖u‖ = 1 := mem_S2_iff.mp hu
    have hdiff_le : ‖W0 x - v u‖ ≤ ‖Fvec u - v u‖ := by
      have hsq : ‖W0 x - v u‖ ^ 2 ≤ ‖Fvec u - v u‖ ^ 2 := by
        rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hnu, mul_one,
          sq_abs, real_inner_smul_right]
        nlinarith [sq_nonneg (inner ℝ (Fvec u - v u) u)]
      nlinarith [norm_nonneg (W0 x - v u), norm_nonneg (Fvec u - v u)]
    have hlt : ‖W0 x - v u‖ < 1 / 3 := lt_of_le_of_lt hdiff_le (hFvec_close u hu)
    have htri : ‖v u‖ ≤ ‖W0 x‖ + ‖W0 x - v u‖ := by
      calc ‖v u‖ = ‖W0 x - (W0 x - v u)‖ := by abel_nf
        _ ≤ ‖W0 x‖ + ‖W0 x - v u‖ := norm_sub_le _ _
    rw [hv_norm u hu] at htri
    linarith
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x hx
    have hnorm_cd : ContDiffAt ℝ 1 (fun z : (E n) => ‖z‖) x :=
      contDiffAt_id.norm ℝ hx
    have hg_cd : ContDiffAt ℝ 1 g x := by
      have hinv : ContDiffAt ℝ 1 (fun z : (E n) => ‖z‖⁻¹ • z) x :=
        (hnorm_cd.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
      exact (hFvec_cd.contDiffAt.of_le (by simp)).comp x hinv
    have hW0_cd : ContDiffAt ℝ 1 W0 x := by
      have hden : (‖x‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      have hcoef : ContDiffAt ℝ 1 (fun z : (E n) => inner ℝ (g z) z / ‖z‖ ^ 2) x :=
        (hg_cd.inner ℝ contDiffAt_id).div (hnorm_cd.pow 2) hden
      exact hg_cd.sub (hcoef.smul contDiffAt_id)
    have hW0_ne : W0 x ≠ 0 := by
      intro h0
      have := hW0_ge x hx
      rw [h0, norm_zero] at this
      linarith
    have hW0_norm_cd : ContDiffAt ℝ 1 (fun z : (E n) => ‖W0 z‖) x :=
      hW0_cd.norm ℝ hW0_ne
    exact (hnorm_cd.div hW0_norm_cd (norm_ne_zero_iff.mpr hW0_ne)).smul hW0_cd
  · intro x hx
    simp only [W, real_inner_smul_right, hW0_orth x hx, mul_zero]
  · intro x hx
    have hW0_pos : 0 < ‖W0 x‖ := lt_of_lt_of_le (by norm_num) (hW0_ge x hx)
    simp only [W, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg x) hW0_pos.le)]
    exact div_mul_cancel₀ ‖x‖ hW0_pos.ne'
lemma isConnected_openShell (hn : 5 ≤ n) :
    IsConnected {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} := by
  let U : Set (E n) := {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  change IsConnected U
  have hprod : IsConnected (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ (S n)) :=
    (isConnected_Ioo (by norm_num : (1 / 2 : ℝ) < 1)).prod (isConnected_S2 hn)
  have himg : (fun p : ℝ × (E n) => p.1 • p.2) '' (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ (S n)) = U := by
    ext x
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, mem_S2_iff, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨r, u⟩, ⟨⟨hr1, hr2⟩, hu⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one]
      exact ⟨hr1, hr2⟩
    · rintro ⟨h1, h2⟩
      have hpos : 0 < ‖x‖ := by linarith
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · simp [smul_smul, mul_inv_cancel₀ hpos.ne']
  rw [← himg]
  exact hprod.image _ (continuous_fst.smul continuous_snd).continuousOn
lemma milnor_shell_props (hn : 5 ≤ n)
    {W : (E n) → (E n)}
    (hW_cd : ∀ x : (E n), x ≠ 0 → ContDiffAt ℝ 1 W x)
    (hW_orth : ∀ x : (E n), x ≠ 0 → inner ℝ x (W x) = 0)
    (hW_norm : ∀ x : (E n), x ≠ 0 → ‖W x‖ = ‖x‖) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, |t| < ε →
        Set.InjOn (fun x => x + t • W x) {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} ∧
        (fun x => x + t • W x) '' {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} =
          Real.sqrt (1 + t ^ 2) • {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} ∧
        ∀ x ∈ {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1},
          0 < (ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ W x).det := by
  let A : Set (E n) := {x : (E n) | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let A' : Set (E n) := {x : (E n) | (1 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let U : Set (E n) := {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  have hA'_nz : ∀ x ∈ A', x ≠ 0 := fun x hx h0 => by
    have := hx.1; rw [h0, norm_zero] at this; linarith
  have hA_sub_A' : A ⊆ A' := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : (E n)) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hA'_comp : IsCompact A' :=
    (isCompact_closedBall (0 : (E n)) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hW_cont_A : ContinuousOn W A := fun x hx =>
    (hW_cd x (hA'_nz x (hA_sub_A' hx))).continuousAt.continuousWithinAt
  have hDf_cont_nz : ContinuousOn (fun x => fderiv ℝ W x) {x : (E n) | x ≠ 0} := by
    have hcdOn : ContDiffOn ℝ 1 W {x : (E n) | x ≠ 0} :=
      fun x hx => (hW_cd x hx).contDiffWithinAt
    exact hcdOn.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  obtain ⟨M0, hM0⟩ := hA'_comp.exists_bound_of_continuousOn
    (hDf_cont_nz.mono fun x hx => hA'_nz x hx)
  let M : ℝ := max M0 1
  have hDf_le : ∀ x ∈ A', ‖fderiv ℝ W x‖ ≤ M := fun x hx =>
    (hM0 x hx).trans (le_max_left _ _)
  let L : ℝ := max M 8
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hM_le_L : M ≤ L := le_max_left _ _
  have hW_lip : ∀ x ∈ A, ∀ y ∈ A, ‖W x - W y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : ‖x - y‖ < 1 / 4
    · have hball_sub : Metric.closedBall x (1 / 4) ⊆ A' := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have h1 : ‖x‖ - ‖z - x‖ ≤ ‖z‖ := by
          have := norm_sub_norm_le x z
          rw [norm_sub_rev] at this
          linarith
        have h2 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
          have := norm_sub_norm_le z x
          linarith
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hconv : Convex ℝ (Metric.closedBall x (1 / 4)) := convex_closedBall x (1 / 4)
      have hbound := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := W) (f' := fderiv ℝ W) (C := M)
        (fun z hz => ((hW_cd z (hA'_nz z (hball_sub hz))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz => hDf_le z (hball_sub hz))
        (Metric.mem_closedBall_self (by norm_num))
        (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hxy.le)
      rw [norm_sub_rev, norm_sub_rev y x] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · push Not at hxy
      have hnx : ‖W x‖ ≤ 1 := by rw [hW_norm x (hA'_nz x (hA_sub_A' hx))]; exact hx.2
      have hny : ‖W y‖ ≤ 1 := by rw [hW_norm y (hA'_nz y (hA_sub_A' hy))]; exact hy.2
      have hle : ‖W x - W y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have h8 : 2 ≤ 8 * ‖x - y‖ := by linarith
      exact hle.trans (h8.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  let ε : ℝ := 1 / (2 * L)
  have hε_pos : 0 < ε := by positivity
  let f : ℝ → (E n) → (E n) := fun t x => x + t • W x
  let Df : ℝ → (E n) → ((E n) →L[ℝ] (E n)) := fun t x =>
    ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ W x
  have hf_norm : ∀ t (x : (E n)), x ≠ 0 → ‖f t x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
    intro t x hx
    have hsq : ‖f t x‖ ^ 2 = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_add_sq_real, real_inner_smul_right,
        hW_orth x hx, mul_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hW_norm x hx]
      ring
    have hnonneg : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := by positivity
    nlinarith [norm_nonneg (f t x)]
  have hf_inj : ∀ t, |t| < ε → Set.InjOn (f t) A := by
    intro t ht x hx y hy heq
    have hsum0 : (x - y) + t • (W x - W y) = 0 := by
      rw [smul_sub]
      calc (x - y) + (t • W x - t • W y) = (x + t • W x) - (y + t • W y) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hdiff : x - y = -(t • (W x - W y)) := eq_neg_of_add_eq_zero_left hsum0
    have hle : ‖x - y‖ ≤ |t| * L * ‖x - y‖ := by
      calc ‖x - y‖ = ‖-(t • (W x - W y))‖ := congrArg norm hdiff
        _ = |t| * ‖W x - W y‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hW_lip x hx y hy) (abs_nonneg t)
        _ = |t| * L * ‖x - y‖ := by ring
    have htL : |t| * L < 1 / 2 := by
      have : |t| * L < ε * L := mul_lt_mul_of_pos_right ht hL_pos
      have heL : ε * L = 1 / 2 := by dsimp only [ε]; field_simp [hL_pos.ne']
      linarith
    have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hf_strict : ∀ t x, x ≠ 0 → HasStrictFDerivAt (f t) (Df t x) x := by
    intro t x hx
    exact (hasStrictFDerivAt_id x).add
      (((hW_cd x hx).hasStrictFDerivAt (by simp)).const_smul t)
  have hDf_inj : ∀ t, |t| < ε → ∀ x ∈ A', Function.Injective (Df t x).toLinearMap := by
    intro t ht x hx
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h0 : w + t • fderiv ℝ W x w = 0 := hw
    have hw_eq : w = -(t • fderiv ℝ W x w) := eq_neg_of_add_eq_zero_left h0
    have hle : ‖w‖ ≤ |t| * M * ‖w‖ := by
      calc ‖w‖ = ‖-(t • fderiv ℝ W x w)‖ := congrArg norm hw_eq
        _ = |t| * ‖fderiv ℝ W x w‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (‖fderiv ℝ W x‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg t)
        _ ≤ |t| * (M * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hDf_le x hx) (norm_nonneg w)) (abs_nonneg t)
        _ = |t| * M * ‖w‖ := by ring
    have htM : |t| * M < 1 / 2 := by
      have h1 : |t| * M ≤ |t| * L := mul_le_mul_of_nonneg_left hM_le_L (abs_nonneg t)
      have h2 : |t| * L < ε * L := mul_lt_mul_of_pos_right ht hL_pos
      have heL : ε * L = 1 / 2 := by dsimp only [ε]; field_simp [hL_pos.ne']
      linarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  have hDf_surj : ∀ t, |t| < ε → ∀ x ∈ A', (Df t x).range = ⊤ := fun t ht x hx =>
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (hDf_inj t ht x hx))
  have hDf_det_pos : ∀ t, |t| < ε → ∀ x ∈ A', 0 < (Df t x).det := by
    intro t ht x hx
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let M0mat := LinearMap.toMatrix b b (fderiv ℝ W x).toLinearMap
    have hcont : Continuous (fun s : ℝ => (Df s x).det) := by
      have heq : (fun s : ℝ => (Df s x).det) =
          fun s => (1 + s • M0mat).det := by
        funext s
        rw [e3_basis_det (Df s x)]
        have h1 : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ (E n)).toLinearMap = 1 :=
          LinearMap.toMatrix_id b
        change (LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ (E n)).toLinearMap +
          s • (fderiv ℝ W x).toLinearMap)).det = (1 + s • M0mat).det
        rw [map_add, map_smul, h1]
      rw [heq]
      refine Continuous.matrix_det ?_
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous (fun s : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j + s * M0mat i j)
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hne : ∀ s, |s| < ε → (Df s x).det ≠ 0 := by
      intro s hs hdet0
      have hinj := hDf_inj s hs x hx
      let e := LinearEquiv.ofBijective (Df s x).toLinearMap
        ⟨hinj, LinearMap.surjective_of_injective hinj⟩
      have h1 : LinearMap.det (e.symm.toLinearMap.comp (Df s x).toLinearMap) = 1 := by
        change LinearMap.det (e.symm.toLinearMap.comp e.toLinearMap) = 1
        rw [e.symm_comp, LinearMap.det_id]
      rw [LinearMap.det_comp] at h1
      change LinearMap.det (Df s x).toLinearMap = 0 at hdet0
      rw [hdet0, mul_zero] at h1
      norm_num at h1
    by_contra hle
    push Not at hle
    have h0 : (Df 0 x).det = 1 := by
      have h1 : (Df 0 x).toLinearMap = LinearMap.id := by simp [Df]
      change LinearMap.det (Df 0 x).toLinearMap = 1
      rw [h1, LinearMap.det_id]
    have hzero : ∃ s ∈ Set.uIcc 0 t, (Df s x).det = 0 := by
      apply intermediate_value_uIcc hcont.continuousOn
      rw [h0]
      exact Set.mem_uIcc.mpr (Or.inr ⟨hle, zero_le_one⟩)
    obtain ⟨s, hs, hdet0⟩ := hzero
    have hs_abs : |s| < ε := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self t) ht)
      · rw [abs_of_nonpos h2]; have := neg_le_neg h1; linarith [neg_le_abs t]
    exact hne s hs_abs hdet0
  refine ⟨ε, hε_pos, fun t ht => ⟨(hf_inj t ht).mono hU_sub_A, ?_, fun x hx =>
    hDf_det_pos t ht x (hA_sub_A' (hU_sub_A hx))⟩⟩
  set r : ℝ := Real.sqrt (1 + t ^ 2) with hr_def
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrU_eq : r • U = {y : (E n) | r * (1 / 2) < ‖y‖ ∧ ‖y‖ < r * 1} := by
    ext y
    simp only [Set.mem_smul_set, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact ⟨mul_lt_mul_of_pos_left h1 hr_pos, mul_lt_mul_of_pos_left h2 hr_pos⟩
    · rintro ⟨h1, h2⟩
      refine ⟨r⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hr_pos.ne' y⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (lt_inv_mul_iff₀ hr_pos).mpr (by linarith)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (inv_mul_lt_iff₀ hr_pos).mpr (by linarith)
  have hsub : f t '' U ⊆ r • U := by
    rintro y ⟨x, hx, rfl⟩
    rw [hrU_eq, Set.mem_ofPred_eq, hf_norm t x (hA'_nz x (hA_sub_A' (hU_sub_A hx)))]
    exact ⟨mul_lt_mul_of_pos_left hx.1 hr_pos, mul_lt_mul_of_pos_left hx.2 hr_pos⟩
  have hopen : IsOpen (f t '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    have hmap := (hf_strict t x (hA'_nz x (hA_sub_A' (hU_sub_A hx)))).map_nhds_eq_of_surj
      (hDf_surj t ht x (hA_sub_A' (hU_sub_A hx)))
    rw [← hmap]
    exact Filter.image_mem_map (hU_open.mem_nhds hx)
  have hclosed_in : f t '' U = (f t '' A) ∩ (r • U) := by
    apply subset_antisymm
    · exact Set.subset_inter (Set.image_mono hU_sub_A) hsub
    · rintro y ⟨⟨x, hxA, rfl⟩, hyrU⟩
      rw [hrU_eq, Set.mem_ofPred_eq, hf_norm t x (hA'_nz x (hA_sub_A' hxA))] at hyrU
      exact ⟨x, ⟨lt_of_mul_lt_mul_left hyrU.1 hr_pos.le,
        lt_of_mul_lt_mul_left hyrU.2 hr_pos.le⟩, rfl⟩
  have hA_img_closed : IsClosed (f t '' A) := by
    have hcont : ContinuousOn (f t) A :=
      continuousOn_id.add (hW_cont_A.const_smul t)
    exact (hA_comp.image_of_continuousOn hcont).isClosed
  have hrU_conn : IsConnected (r • U) :=
    (isConnected_openShell hn).image (fun x => r • x) (continuousOn_id.const_smul r)
  have hne : (f t '' U).Nonempty := by
    let x0 : (E n) := (3 / 4 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
    have hx0 : x0 ∈ U := by
      simp only [U, Set.mem_ofPred_eq, x0, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single]
      norm_num
    exact ⟨f t x0, x0, hx0, rfl⟩
  have hcompl_open : IsOpen ((f t '' A)ᶜ) := hA_img_closed.isOpen_compl
  have hcov : r • U ⊆ (f t '' U) ∪ (f t '' A)ᶜ := by
    intro y hy
    by_cases hmem : y ∈ f t '' A
    · exact Or.inl (hclosed_in ▸ ⟨hmem, hy⟩)
    · exact Or.inr hmem
  have hnot_empty : ((r • U) ∩ (f t '' U)).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hsub hy, hy⟩
  have hleft : r • U ⊆ f t '' U := by
    intro y hy
    by_contra hy_not
    have hy_compl : y ∈ (f t '' A)ᶜ := (hcov hy).resolve_left hy_not
    obtain ⟨z, _, hzU, hzC⟩ :=
      hrU_conn.isPreconnected (f t '' U) (f t '' A)ᶜ hopen hcompl_open hcov hnot_empty
        ⟨y, hy, hy_compl⟩
    exact hzC (Set.image_mono hU_sub_A hzU)
  exact subset_antisymm hsub hleft
lemma hairy_ball (hn : 5 ≤ n) (ho : Odd n)
    (v : (E n) → (E n))
    (hv_cont : ContinuousOn v (S n))
    (hv_orth : ∀ u ∈ (S n), inner ℝ u (v u) = 0)
    (hv_norm : ∀ u ∈ (S n), ‖v u‖ = 1) :
    False := by
  obtain ⟨W, hW_cd, hW_orth, hW_norm⟩ :=
    smooth_tangent_field_of_continuous hn v hv_cont hv_orth hv_norm
  obtain ⟨ε, hε_pos, hprops⟩ := milnor_shell_props hn hW_cd hW_orth hW_norm
  let A : Set (E n) := {x : (E n) | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let U : Set (E n) := {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  have hA_nz : ∀ x ∈ A, x ≠ 0 := fun x hx h0 => by
    have := hx.1; rw [h0, norm_zero] at this; linarith
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : (E n)) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hDf_cont_nz : ContinuousOn (fun x => fderiv ℝ W x) {x : (E n) | x ≠ 0} := by
    have hcdOn : ContDiffOn ℝ 1 W {x : (E n) | x ≠ 0} :=
      fun x hx => (hW_cd x hx).contDiffWithinAt
    exact hcdOn.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  have hU_vol_pos : 0 < volume U := by
    let x0 : (E n) := (3 / 4 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
    have hx0 : x0 ∈ U := by
      simp only [U, Set.mem_ofPred_eq, x0, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single]
      norm_num
    exact hU_open.measure_pos volume ⟨x0, hx0⟩
  have hU_vol_lt_top : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => by
      show x ∈ Metric.closedBall (0 : (E n)) 1
      simp [Metric.mem_closedBall, hx.2.le]) measure_closedBall_lt_top
  let V : ℝ := (volume U).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hU_vol_pos.ne' hU_vol_lt_top.ne
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Mmat : (E n) → Matrix (Fin n) (Fin n) ℝ := fun x =>
    LinearMap.toMatrix b b (fderiv ℝ W x).toLinearMap
  have hMmat_cont : ContinuousOn Mmat A := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hproj : Continuous (fun T : (E n) →L[ℝ] (E n) =>
        LinearMap.toMatrix b b T.toLinearMap i j) := by
      have h1 : ∀ T : (E n) →L[ℝ] (E n), LinearMap.toMatrix b b T.toLinearMap i j =
          (T (EuclideanSpace.single j (1 : ℝ))) i := by
        intro T
        simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      simp_rw [h1]
      exact (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous.comp
        (ContinuousLinearMap.apply ℝ (E n) (EuclideanSpace.single j (1 : ℝ))).continuous
    exact hproj.comp_continuousOn (hDf_cont_nz.mono hA_nz)
  let c : Fin (n + 1) → (E n) → ℝ := fun i x => (1 + ((i : ℕ) : ℝ) • Mmat x).det
  let ℓ : Fin (n + 1) → Polynomial ℝ := fun i =>
    Lagrange.basis Finset.univ (fun i : Fin (n + 1) => ((i : ℕ) : ℝ)) i
  let Df : ℝ → (E n) → ((E n) →L[ℝ] (E n)) := fun t x =>
    ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ W x
  have hdet_poly : ∀ t x, (Df t x).det = ∑ i, c i x * (ℓ i).eval t := by
    intro t x
    rw [e3_basis_det (Df t x)]
    have hmat : LinearMap.toMatrix b b (Df t x).toLinearMap = 1 + t • Mmat x := by
      have h1 : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ (E n)).toLinearMap = 1 :=
        LinearMap.toMatrix_id b
      change LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ (E n)).toLinearMap +
        t • (fderiv ℝ W x).toLinearMap) = 1 + t • Mmat x
      rw [map_add, map_smul, h1]
    rw [hmat]
    exact det_interp (Mmat x) t
  have hint_c : ∀ g : (E n) → ℝ, ContinuousOn g A → IntegrableOn g U volume := fun g hg =>
    (hg.integrableOn_compact hA_comp).mono_set hU_sub_A
  have hint : ∀ i, IntegrableOn (c i) U volume := by
    intro i
    apply hint_c
    have hs : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => ((i : ℕ) : ℝ) • A :=
      continuous_const_smul _
    have hc : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => (1 + ((i : ℕ) : ℝ) • A).det :=
      (continuous_const.add hs).matrix_det
    exact hc.comp_continuousOn hMmat_cont
  let P : Polynomial ℝ := ∑ i, Polynomial.C (∫ x in U, c i x ∂volume) * ℓ i
  have hP : ∀ t, P.eval t = ∑ i, (∫ x in U, c i x ∂volume) * (ℓ i).eval t := by
    intro t
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have hpoly_eq : ∀ t : ℝ, |t| < ε →
      (P.eval t) ^ 2 = V ^ 2 * (1 + t ^ 2) ^ n := by
    intro t ht
    obtain ⟨hinj, himg, hdet_pos⟩ := hprops t ht
    set r : ℝ := Real.sqrt (1 + t ^ 2) with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hU_meas
      (f := fun x => x + t • W x) (f' := Df t)
      (fun x hx => ((hasStrictFDerivAt_id x).add
        (((hW_cd x (hA_nz x (hU_sub_A hx))).hasStrictFDerivAt (by simp)).const_smul t)).hasFDerivAt.hasFDerivWithinAt)
      hinj
      (fun _ => (1 : ℝ))
    have hLHS : ∫ _ in (fun x => x + t • W x) '' U, (1 : ℝ) ∂volume = r ^ n * V := by
      rw [himg, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Measure.addHaar_smul_of_nonneg volume hr_pos.le U, e3_finrank,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hRHS : ∫ x in U, |(Df t x).det| • (1 : ℝ) ∂volume =
        P.eval t := by
      have hcongr : Set.EqOn (fun x => |(Df t x).det| • (1 : ℝ))
          (fun x => ∑ i, c i x * (ℓ i).eval t) U := by
        intro x hx
        dsimp only
        rw [smul_eq_mul, mul_one, abs_of_pos (hdet_pos x hx), hdet_poly t x]
      rw [setIntegral_congr_fun hU_meas hcongr, hP,
        integral_finsetSum _ (fun i _ => (hint i).mul_const _)]
      exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
    have heq : P.eval t = r ^ n * V := by
      linarith [hcov, hLHS, hRHS]
    rw [heq, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  exact no_poly ho hε_pos hV_pos.ne' hpoly_eq
lemma hemi_section (Q : (E n) → ((E n) →L[ℝ] (E n)))
    (hQ_cont : ContinuousOn Q (S n))
    (hQ_idem : ∀ u ∈ (S n), ∀ x : (E n), Q u (Q u x) = Q u x)
    (p0 : E n) (hp0 : p0 ∈ (S n)) (e0 : E n) (he0_norm : ‖e0‖ = 1) (he0_Q : Q p0 e0 = e0) :
    ∃ w : (E n) → (E n),
      ContinuousOn w {u ∈ (S n) | 0 ≤ inner ℝ u p0} ∧
      (∀ u ∈ (S n), 0 ≤ inner ℝ u p0 → ‖w u‖ = 1) ∧
      (∀ u ∈ (S n), 0 ≤ inner ℝ u p0 → Q u (w u) = w u) := by
  have hunif : UniformContinuousOn Q (S n) :=
    isCompact_S2.uniformContinuousOn_of_continuous hQ_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / δ)
  have hM_pos : 0 < (M : ℝ) := lt_trans (by positivity) hM
  have hM_step : 8 / (M : ℝ) < δ :=
    (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀ hδ_pos).mp hM |>.trans_eq (mul_comm _ _))
  let H : Set (E n) := {u ∈ (S n) | 0 ≤ inner ℝ u p0}
  let raw : ℝ → (E n) → (E n) := fun t u => (1 - t) • p0 + t • u
  let γ : ℝ → (E n) → (E n) := fun t u => ‖raw t u‖⁻¹ • raw t u
  have hraw_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, 1 / 2 ≤ ‖raw t u‖ := by
    intro t ht u hu
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖raw t u‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1,
        mem_S2_iff.mp hp0, mem_S2_iff.mp hu.1, mul_one, mul_one]
      have hinner : inner ℝ ((1 - t) • p0) (t • u) = (1 - t) * t * inner ℝ u p0 := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm p0 u]
        ring
      rw [hinner]
      have h1 : 0 ≤ (1 - t) * t * inner ℝ u p0 := by
        have := hu.2; have := ht.1; have := ht.2; positivity
      nlinarith
    nlinarith [norm_nonneg (raw t u)]
  have hγ_S2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, γ t u ∈ (S n) := by
    intro t ht u hu
    have hpos : 0 < ‖raw t u‖ := lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu)
    rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  have hγ_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (γ t) H := by
    intro t ht
    have hrc : ContinuousOn (raw t) H :=
      continuousOn_const.add (continuousOn_id.const_smul t)
    exact ((continuous_norm.comp_continuousOn hrc).inv₀ fun u hu =>
      ne_of_gt (lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu))).smul hrc
  have hγ_step : ∀ j : ℕ, j < M → ∀ u ∈ H,
      dist (γ (((j + 1 : ℕ) : ℝ) / M) u) (γ ((j : ℝ) / M) u) < δ := by
    intro j hj u hu
    set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
    set t0 : ℝ := (j : ℝ) / M
    have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj.le)⟩
    have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
    set a := raw t1 u
    set b := raw t0 u
    have ha : 1 / 2 ≤ ‖a‖ := hraw_norm t1 ht1 u hu
    have hb : 1 / 2 ≤ ‖b‖ := hraw_norm t0 ht0 u hu
    have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (by norm_num) ha
    have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by norm_num) hb
    have hab : ‖a - b‖ ≤ 2 / (M : ℝ) := by
      have hdiff : a - b = (t1 - t0) • (u - p0) := by
        dsimp only [a, b, raw]; module
      have ht_diff : t1 - t0 = 1 / (M : ℝ) := by
        dsimp only [t1, t0]; push_cast; ring
      rw [hdiff, ht_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hM_pos)]
      have hup : ‖u - p0‖ ≤ 2 := (norm_sub_le u p0).trans
        (by rw [mem_S2_iff.mp hu.1, mem_S2_iff.mp hp0]; norm_num)
      calc (1 / (M : ℝ)) * ‖u - p0‖ ≤ (1 / (M : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left hup (by positivity)
        _ = 2 / (M : ℝ) := by ring
    have hnorm_diff : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 4 * ‖a - b‖ := by
      have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
          ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by module
      rw [hsplit]
      have h1 : ‖‖a‖⁻¹ • (a - b)‖ ≤ 2 * ‖a - b‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
        have : ‖a‖⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ ha_pos (by norm_num)]; linarith
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ 2 * ‖a - b‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hsub : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
          field_simp [ha_pos.ne', hb_pos.ne']
        rw [hsub, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
        have hcancel : |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
          field_simp [ha_pos.ne', hb_pos.ne']
        rw [hcancel]
        have htri : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
          rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
        have hinv : 1 / ‖a‖ ≤ 2 := by
          rw [div_le_iff₀ ha_pos]; linarith
        calc |‖b‖ - ‖a‖| / ‖a‖ = (1 / ‖a‖) * |‖b‖ - ‖a‖| := by ring
          _ ≤ 2 * ‖a - b‖ := mul_le_mul hinv htri (abs_nonneg _) (by norm_num)
      exact (norm_add_le _ _).trans (by linarith)
    rw [dist_eq_norm]
    calc ‖γ t1 u - γ t0 u‖ ≤ 4 * ‖a - b‖ := hnorm_diff
      _ ≤ 4 * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left hab (by norm_num)
      _ = 8 / (M : ℝ) := by ring
      _ < δ := hM_step
  have hstep : ∀ j : ℕ, j ≤ M →
      ∃ w : (E n) → (E n),
        ContinuousOn w H ∧
        (∀ u ∈ H, ‖w u‖ = 1) ∧
        (∀ u ∈ H, Q (γ ((j : ℝ) / M) u) (w u) = w u) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => e0, continuousOn_const, fun _ _ => he0_norm, fun u _ => ?_⟩
      have hγ0 : γ 0 u = p0 := by
        simp [γ, raw, mem_S2_iff.mp hp0]
      rw [Nat.cast_zero, zero_div, hγ0]
      exact he0_Q
    | succ j ih =>
      intro hj
      obtain ⟨wj, hwj_cont, hwj_norm, hwj_fix⟩ := ih (Nat.le_of_succ_le hj)
      set t0 : ℝ := (j : ℝ) / M
      set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
      have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast (Nat.le_of_succ_le hj))⟩
      have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
      let raw_w : (E n) → (E n) := fun u => Q (γ t1 u) (wj u)
      have hraw_w_ge : ∀ u ∈ H, 1 / 2 < ‖raw_w u‖ := by
        intro u hu
        have hdist_Q : ‖Q (γ t1 u) - Q (γ t0 u)‖ < 1 / 2 := by
          rw [← dist_eq_norm]
          exact hδ _ (hγ_S2 t1 ht1 u hu) _ (hγ_S2 t0 ht0 u hu) (hγ_step j hj u hu)
        have hsub : ‖raw_w u - wj u‖ < 1 / 2 := by
          have heq : raw_w u - wj u = (Q (γ t1 u) - Q (γ t0 u)) (wj u) := by
            simp [raw_w, hwj_fix u hu]
          rw [heq]
          calc ‖(Q (γ t1 u) - Q (γ t0 u)) (wj u)‖
              ≤ ‖Q (γ t1 u) - Q (γ t0 u)‖ * ‖wj u‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖Q (γ t1 u) - Q (γ t0 u)‖ := by rw [hwj_norm u hu, mul_one]
            _ < 1 / 2 := hdist_Q
        have htri : ‖wj u‖ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := by
          calc ‖wj u‖ = ‖raw_w u - (raw_w u - wj u)‖ := by abel_nf
            _ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := norm_sub_le _ _
        rw [hwj_norm u hu] at htri
        linarith
      let wnext : (E n) → (E n) := fun u => ‖raw_w u‖⁻¹ • raw_w u
      have hraw_w_cont : ContinuousOn raw_w H :=
        (hQ_cont.comp (hγ_cont t1 ht1) (fun u hu => hγ_S2 t1 ht1 u hu)).clm_apply hwj_cont
      refine ⟨wnext, ?_, ?_, ?_⟩
      · exact ((continuous_norm.comp_continuousOn hraw_w_cont).inv₀ fun u hu =>
          ne_of_gt (lt_trans (by norm_num) (hraw_w_ge u hu))).smul hraw_w_cont
      · intro u hu
        have hpos : 0 < ‖raw_w u‖ := lt_trans (by norm_num) (hraw_w_ge u hu)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · intro u hu
        simp only [wnext, raw_w, map_smul, hQ_idem _ (hγ_S2 t1 ht1 u hu)]
  obtain ⟨wM, hwM_cont, hwM_norm, hwM_fix⟩ := hstep M le_rfl
  have hγ1 : ∀ u ∈ H, γ ((M : ℝ) / M) u = u := by
    intro u hu
    rw [div_self hM_pos.ne']
    simp [γ, raw, mem_S2_iff.mp hu.1]
  refine ⟨wM, hwM_cont, fun u hu1 hu2 => hwM_norm u ⟨hu1, hu2⟩, fun u hu1 hu2 => ?_⟩
  simpa [hγ1 u ⟨hu1, hu2⟩] using hwM_fix u ⟨hu1, hu2⟩
lemma sphere_iff (u : E n) : u ∈ S n ↔ ∑ i, u i * u i = 1 := by
  rw [mem_S2_iff]
  have h := EuclideanSpace.norm_sq_eq u
  have h' : ∑ i, u i * u i = ‖u‖ ^ 2 := by
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [h']
  constructor
  · intro h1
    rw [h1, one_pow]
  · intro h1
    nlinarith [norm_nonneg u]
lemma inner_eq (u v : E n) : inner ℝ u v = dotProduct u.ofLp v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp
lemma no_split (hn : 5 ≤ n) (ho : Odd n) (Q F : (E n) → ((E n) →L[ℝ] (E n)))
    (hQc : ContinuousOn Q (S n)) (hFc : ContinuousOn F (S n))
    (hQi : ∀ u ∈ (S n), ∀ x : (E n), Q u (Q u x) = Q u x)
    (hFi : ∀ u ∈ (S n), ∀ x : (E n), F u (F u x) = F u x)
    (hFQ : ∀ u ∈ (S n), ∀ x : (E n), F u (Q u x) = 0)
    (hQo : ∀ u ∈ (S n), ∀ x : (E n), inner ℝ u (Q u x) = 0)
    (hFo : ∀ u ∈ (S n), ∀ x : (E n), inner ℝ u (F u x) = 0)
    (hQ1 : ∀ u ∈ (S n), ∃ e : E n, ‖e‖ = 1 ∧ Q u e = e)
    (hF1 : ∀ u ∈ (S n), ∃ e : E n, ‖e‖ = 1 ∧ F u e = e) : False := by
  let N : (E n) := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have hN : N ∈ (S n) := by simp [N]
  have hN' : -N ∈ (S n) := by simp [N]
  have hNN : inner ℝ N N = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, mem_S2_iff.1 hN, one_pow]
  obtain ⟨e, he, hQe⟩ := hQ1 N hN
  obtain ⟨f, hf, hFf⟩ := hF1 (-N) hN'
  obtain ⟨w, hwc, hw1, hwQ⟩ := hemi_section Q hQc hQi N hN e he hQe
  obtain ⟨z, hzc, hz1, hzF⟩ := hemi_section F hFc hFi (-N) hN' f hf hFf
  let h : E n → ℝ := fun u => inner ℝ u N
  have hh : Continuous h := continuous_id.inner continuous_const
  let s : E n → E n := fun u => u - (2 * h u) • N
  have hs : Continuous s := continuous_id.sub ((continuous_const.mul hh).smul continuous_const)
  have hhs : ∀ u, h (s u) = -h u := by
    intro u
    change inner ℝ (u - (2 * h u) • N) N = -h u
    rw [inner_sub_left, real_inner_smul_left, hNN]
    change h u - _ = _
    ring
  have hsS : ∀ u ∈ S n, s u ∈ S n := by
    intro u hu
    rw [mem_S2_iff] at hu ⊢
    have h1 : ‖s u‖ ^ 2 = 1 := by
      change ‖u - (2 * h u) • N‖ ^ 2 = 1
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, mem_S2_iff.1 hN, hu,
        Real.norm_eq_abs, sq_abs]
      change 1 ^ 2 - 2 * (2 * h u * h u) + _ = _
      ring
    nlinarith [norm_nonneg (s u)]
  let Dp : Set (E n) := {u ∈ (S n) | 0 ≤ inner ℝ u N}
  let Dm : Set (E n) := {u ∈ (S n) | 0 ≤ inner ℝ u (-N)}
  have hDm : ∀ u, u ∈ Dm ↔ u ∈ S n ∧ h u ≤ 0 := by
    intro u
    change (u ∈ S n ∧ 0 ≤ inner ℝ u (-N)) ↔ _
    rw [inner_neg_right]
    change (u ∈ S n ∧ 0 ≤ -h u) ↔ _
    rw [neg_nonneg]
  let y : E n → E n := fun u => Q u (w (s u)) + (-h u) • z u
  have hyc : ContinuousOn y Dm := by
    have hsub : Dm ⊆ S n := fun u hu => hu.1
    have hmaps : MapsTo s Dm Dp := by
      intro u hu
      have hu' := (hDm u).1 hu
      refine ⟨hsS u hu.1, ?_⟩
      change 0 ≤ h (s u)
      rw [hhs]
      linarith [hu'.2]
    exact ((hQc.mono hsub).clm_apply (hwc.comp hs.continuousOn hmaps)).add
      (hh.neg.continuousOn.smul hzc)
  let v : E n → E n := fun u => if 0 ≤ h u then w u else y u
  have hvp : EqOn v w Dp := fun u hu => if_pos hu.2
  have heq : ∀ u ∈ S n, h u = 0 → y u = w u := by
    intro u hu h0
    have h1 : s u = u := by
      change u - (2 * h u) • N = u
      rw [h0, mul_zero, zero_smul, sub_zero]
    change Q u (w (s u)) + (-h u) • z u = w u
    rw [h1, h0, neg_zero, zero_smul, add_zero]
    exact hwQ u hu h0.ge
  have hvm : EqOn v y Dm := by
    intro u hu
    have hu' := (hDm u).1 hu
    by_cases h0 : 0 ≤ h u
    · rw [show v u = w u from if_pos h0]
      exact (heq u hu'.1 (le_antisymm hu'.2 h0)).symm
    · exact if_neg h0
  have hDp_closed : IsClosed Dp := isCompact_S2.isClosed.inter (isClosed_le continuous_const hh)
  have hh' : Continuous fun u : E n => (inner ℝ u (-N) : ℝ) := continuous_id.inner continuous_const
  have hDm_closed : IsClosed Dm := isCompact_S2.isClosed.inter (isClosed_le continuous_const hh')
  have hU : Dp ∪ Dm = S n := by
    ext u
    constructor
    · rintro (hu | hu) <;> exact hu.1
    · intro hu
      rcases le_total 0 (h u) with h1 | h1
      · exact Or.inl ⟨hu, h1⟩
      · exact Or.inr ((hDm u).2 ⟨hu, h1⟩)
  have hvc : ContinuousOn v (S n) := by
    rw [← hU]
    exact ContinuousOn.union_of_isClosed (hwc.congr hvp) (hyc.congr hvm) hDp_closed hDm_closed
  have hv0 : ∀ u ∈ S n, v u ≠ 0 := by
    intro u hu h0
    by_cases h1 : 0 ≤ h u
    · have h2 := hw1 u hu h1
      rw [← hvp ⟨hu, h1⟩, h0, norm_zero] at h2
      exact zero_ne_one h2
    · have h2 : u ∈ Dm := (hDm u).2 ⟨hu, (not_le.1 h1).le⟩
      rw [hvm h2] at h0
      have h3 : F u (y u) = (-h u) • z u := by
        change F u (Q u (w (s u)) + (-h u) • z u) = _
        rw [map_add, map_smul, hFQ u hu, zero_add, hzF u hu h2.2]
      rw [h0, map_zero] at h3
      have h4 := congrArg norm h3
      rw [norm_zero, norm_smul, hz1 u hu h2.2, mul_one, Real.norm_eq_abs] at h4
      have h5 := abs_eq_zero.1 h4.symm
      exact h1 (by linarith)
  have hvo : ∀ u ∈ S n, inner ℝ u (v u) = 0 := by
    intro u hu
    by_cases h1 : 0 ≤ h u
    · rw [hvp ⟨hu, h1⟩, ← hwQ u hu h1]
      exact hQo u hu _
    · have h2 : u ∈ Dm := (hDm u).2 ⟨hu, (not_le.1 h1).le⟩
      rw [hvm h2]
      change inner ℝ u (Q u (w (s u)) + (-h u) • z u) = 0
      rw [inner_add_right, hQo u hu, real_inner_smul_right, ← hzF u hu h2.2, hFo u hu, mul_zero,
        add_zero]
  refine hairy_ball hn ho (fun u => ‖v u‖⁻¹ • v u) ?_ ?_ ?_
  · exact (hvc.norm.inv₀ fun u hu => norm_ne_zero_iff.2 (hv0 u hu)).smul hvc
  · intro u hu
    rw [real_inner_smul_right, hvo u hu, mul_zero]
  · intro u hu
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 u hu))]
lemma unit_fixed {Q : Matrix (Fin n) (Fin n) ℝ} (h2 : Q * Q = Q) (h3 : Q.trace ≠ 0) :
    ∃ e : Fin n → ℝ, ∑ i, e i * e i = 1 ∧ Q.mulVec e = e := by
  obtain ⟨x, hx⟩ : ∃ x, Q.mulVec x ≠ 0 := by
    by_contra h
    push Not at h
    have : Q = 0 := Matrix.ext_of_mulVec_single fun i => by rw [h, Matrix.zero_mulVec]
    rw [this] at h3
    simp at h3
  set y := Q.mulVec x with hy
  have hQy : Q.mulVec y = y := by rw [hy, Matrix.mulVec_mulVec, h2]
  have hp : 0 < dotProduct y y := by
    refine lt_of_le_of_ne ?_ fun h0 => hx (dotProduct_self_eq_zero.1 h0.symm)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨(Real.sqrt (dotProduct y y))⁻¹ • y, ?_, by rw [Matrix.mulVec_smul, hQy]⟩
  change dotProduct ((Real.sqrt (dotProduct y y))⁻¹ • y) ((Real.sqrt (dotProduct y y))⁻¹ • y) = 1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H1_R1_H2
open OMA.P_wp_osserman_conjecture_R2_H2_R1_H1_R1_H2 in
theorem sub_H2 : OMA.R_wp_osserman_conjecture_R2_H2_R1_H1_R1.H2 := by
  intro n hn ho r hr hrn Q hc h1 h2 h3 h4
  let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (E n →L[ℝ] E n) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hTa : ∀ A x, (T A x).ofLp = A.mulVec x.ofLp := fun A x => by
    simp [T]
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  let F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun u => 1 - Matrix.vecMulVec u u - Q u
  have hcp := fun u hu =>
    OMA.R_wp_osserman_conjecture_R2_H2_R1_H1_R1.compl (Q := Q u) hu (h1 u hu) (h2 u hu) (h3 u hu)
  have hFc : ContinuousOn F {u | ∑ i, u i * u i = 1} := by
    refine ContinuousOn.sub (Continuous.continuousOn (continuous_const.sub ?_)) hc
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.vecMulVec_apply]
    fun_prop
  have hFQ : ∀ u, ∑ i, u i * u i = 1 → F u * Q u = 0 := by
    intro u hu
    have a : Matrix.vecMul u (Q u) = 0 := by
      rw [← Matrix.mulVec_transpose, h1 u hu, h3 u hu]
    change (1 - Matrix.vecMulVec u u - Q u) * Q u = 0
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, h2 u hu, Matrix.vecMulVec_mul, a]
    ext i j
    simp
  have hidem : ∀ A B C : Matrix (Fin n) (Fin n) ℝ, A * B = C → ∀ x, T A (T B x) = T C x := by
    intro A B C hABC x
    apply WithLp.ofLp_injective
    rw [hTa, hTa, hTa, Matrix.mulVec_mulVec, hABC]
  have horth : ∀ A : Matrix (Fin n) (Fin n) ℝ, ∀ u : E n, A.transpose = A →
      A.mulVec u.ofLp = 0 → ∀ x, inner ℝ u (T A x) = 0 := by
    intro A u hA hu x
    rw [inner_eq, hTa, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, hu,
      zero_dotProduct]
  have hunit : ∀ A : Matrix (Fin n) (Fin n) ℝ, A * A = A → A.trace ≠ 0 →
      ∃ e : E n, ‖e‖ = 1 ∧ T A e = e := by
    intro A hA hA'
    obtain ⟨e, he, hAe⟩ := unit_fixed hA hA'
    refine ⟨WithLp.toLp 2 e, ?_, ?_⟩
    · rw [← mem_S2_iff, sphere_iff]
      exact he
    · apply WithLp.ofLp_injective
      rw [hTa]
      exact hAe
  have hS : ∀ u ∈ S n, ∑ i, u.ofLp i * u.ofLp i = 1 := fun u hu => (sphere_iff u).1 hu
  have hcont : ∀ G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
      ContinuousOn G {u | ∑ i, u i * u i = 1} → ContinuousOn (fun u : E n => T (G u.ofLp)) (S n) :=
    fun G hG => hTc.comp_continuousOn (hG.comp (PiLp.continuous_ofLp 2 _).continuousOn hS)
  refine no_split hn ho (fun u => T (Q u.ofLp)) (fun u => T (F u.ofLp)) (hcont Q hc) (hcont F hFc)
    (fun u hu => hidem _ _ _ (h2 _ (hS u hu)))
    (fun u hu => hidem _ _ _ (hcp _ (hS u hu)).2.1)
    (fun u hu x => ?_)
    (fun u hu => horth _ u (h1 _ (hS u hu)) (h3 _ (hS u hu)))
    (fun u hu => horth _ u (hcp _ (hS u hu)).1 (hcp _ (hS u hu)).2.2.1)
    (fun u hu => hunit _ (h2 _ (hS u hu)) ?_)
    (fun u hu => hunit _ (hcp _ (hS u hu)).2.1 ?_)
  · rw [hidem _ _ _ (hFQ _ (hS u hu)) x, map_zero]
    rfl
  · rw [h4 _ (hS u hu)]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  · rw [(hcp _ (hS u hu)).2.2.2, h4 _ (hS u hu)]
    have a : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have b : (2 : ℝ) * r + 1 ≤ n := by exact_mod_cast hrn
    linarith
end
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1.H1 :=
  OMA.R_wp_osserman_conjecture_R2_H2_R1_H1_R1.main sub_H1 sub_H2
