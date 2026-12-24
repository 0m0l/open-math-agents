import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-
A splitting of the sphere of dimension 15 by great spheres of dimension 7, given by a quadratic field
of projections, comes from nine anticommuting symmetric involutions. Then the curvature tensor is the
tensor of the Cayley projective plane.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2
open scoped BigOperators
open Matrix in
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

open Matrix
lemma t0_jac {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) (l i : Fin 16) :
    ∑ j, ∑ k, u j * u k * (((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0) : ℝ)) =
      (1 : Matrix (Fin 16) (Fin 16) ℝ) l i - u l * u i := by
  have := cliffTensor_jacobi (n := 16) (m := 0) 1 (fun s => Fin.elim0 s) (fun s => Fin.elim0 s)
    (CT := fun i j k l => ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0))) (fun i j k l => by simp)
    (fun s => s.elim0) hu l i
  rw [this]
  simp [Matrix.vecMulVec_apply]

lemma t0_sym :
    (∀ i j k l : Fin 16, (((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0) : ℝ)) =
      -((if j = l then 1 else 0) * (if i = k then 1 else 0) -
      (if i = l then 1 else 0) * (if j = k then 1 else 0))) ∧
    (∀ i j k l : Fin 16, (((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0) : ℝ)) =
      -((if i = k then 1 else 0) * (if j = l then 1 else 0) -
      (if j = k then 1 else 0) * (if i = l then 1 else 0))) ∧
    (∀ i j k l : Fin 16, (((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0) : ℝ)) +
      ((if j = l then 1 else 0) * (if k = i then 1 else 0) -
      (if k = l then 1 else 0) * (if j = i then 1 else 0)) +
      ((if k = l then 1 else 0) * (if i = j then 1 else 0) -
      (if i = l then 1 else 0) * (if k = j then 1 else 0)) = 0) := by
  refine ⟨fun i j k l => by ring, fun i j k l => by ring, fun i j k l => ?_⟩
  simp only [eq_comm (a := k) (b := i), eq_comm (a := j) (b := i), eq_comm (a := k) (b := j)]
  ring

/-- The Jacobi matrix of a curvature tensor is symmetric and kills u. -/
lemma jac_symm {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (u : Fin 16 → ℝ) :
    (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).transpose =
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) := by
  have h4 : ∀ i j k l, R i j k l = R k l i j := by
    intro i j k l
    linarith [r3 i j k l, r3 j k l i, r3 k l i j, r3 l i j k, r1 i j k l, r2 i j k l, r1 j k i l,
      r2 j k i l, r1 k i j l, r2 k i j l, r1 j k l i, r2 j k l i, r1 k l j i, r2 k l j i,
      r1 l j k i, r2 l j k i, r1 k l i j, r2 k l i j, r1 l i k j, r2 l i k j, r1 i k l j,
      r2 i k l j, r1 l i j k, r2 l i j k, r1 i j l k, r2 i j l k, r1 j l i k, r2 j l i k]
  ext l i
  rw [transpose_apply, of_apply, of_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [h4 l k j i, r1 j i l k, r2 i j l k]
  ring

lemma jac_self {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (r1 : ∀ i j k l, R i j k l = -R j i k l) (u : Fin 16 → ℝ) :
    (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec u = 0 := by
  ext l
  simp only [mulVec, dotProduct, of_apply, Pi.zero_apply, Finset.sum_mul]
  have e : ∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i =
      -∑ i, ∑ j, ∑ k, u j * u k * R i j k l * u i := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [r1 j i k l]
    ring
  linarith

/-- The Jacobi operator of the Cayley tensor, by entries. -/
lemma cay_jac {m : ℕ} (S : Fin m → Matrix (Fin 16) (Fin 16) ℝ) (hS : ∀ s, (S s).transpose = S s)
    {u : Fin 16 → ℝ} (hu : ∑ x, u x * u x = 1) (l i : Fin 16) :
    ∑ j, ∑ k, u j * u k * (2 / 3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        1 / 3 * ∑ s, (S s i l * S s j k - S s j l * S s i k)) =
      2 / 3 * ((1 : Matrix (Fin 16) (Fin 16) ℝ) l i - u l * u i) + 1 / 3 * ∑ s, (((S s).mulVec u ⬝ᵥ u) * S s l i -
        (S s).mulVec u l * (S s).mulVec u i) := by
  have hs : ∀ s x y, S s y x = S s x y := fun s x y => congrFun (congrFun (hS s) x) y
  have h0 := cliffTensor_jacobi (n := 16) (m := 0) 1 (fun s => Fin.elim0 s) (fun s => Fin.elim0 s)
    (CT := fun i j k l => ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0))) (fun i j k l => by simp) (fun s => s.elim0) hu l i
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_smul, Matrix.sub_apply,
    vecMulVec_apply] at h0
  rw [← h0]
  have q1 : ∀ s, ∑ j, ∑ k, u j * u k * (S s i l * S s j k) = ((S s).mulVec u ⬝ᵥ u) * S s l i := by
    intro s
    simp only [mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hs s l i]; ring
  have q2 : ∀ s, ∑ j, ∑ k, u j * u k * (S s j l * S s i k) =
      (S s).mulVec u l * (S s).mulVec u i := by
    intro s
    simp only [mulVec, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hs s l j]; ring
  have e1 : ∀ s, ((S s).mulVec u ⬝ᵥ u) * S s l i - (S s).mulVec u l * (S s).mulVec u i =
      ∑ j, ∑ k, u j * u k * (S s i l * S s j k - S s j l * S s i k) := by
    intro s
    rw [← q1, ← q2]
    simp only [mul_sub, Finset.sum_sub_distrib]
  simp only [e1]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  ring


abbrev V := Fin 16 → ℝ
abbrev Mat := Matrix (Fin 16) (Fin 16) ℝ

lemma mat_sq_zero {D : Mat} (h : D.transpose = D) (h2 : (D * D).trace = 0) : D = 0 := by
  ext i j
  simp only [trace, diag_apply, mul_apply] at h2
  have hs : ∀ x y, D y x = D x y := fun x y => congrFun (congrFun h x) y
  have a1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => by rw [hs i j]; exact mul_self_nonneg (D i j)).1 h2 i (Finset.mem_univ i)
  have a2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
    rw [hs i j]; exact mul_self_nonneg (D i j)).1 a1 j (Finset.mem_univ j)
  rw [hs i j] at a2
  simpa using mul_self_eq_zero.1 a2

lemma sdot {A : Mat} (hA : A.transpose = A) (x y : V) : A.mulVec x ⬝ᵥ y = x ⬝ᵥ A.mulVec y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

lemma vec_zero {x : V} (h : x ⬝ᵥ x = 0) : x = 0 := dotProduct_self_eq_zero.1 h

/-- Two symmetric involutions of trace zero agree when one +1 space is in the other. -/
lemma inv_eq {A C : Mat} (a1 : A.transpose = A) (c1 : C.transpose = C) (a2 : A * A = 1)
    (c2 : C * C = 1) (a3 : A.trace = 0) (c3 : C.trace = 0)
    (h : ∀ y : V, A.mulVec y = y → C.mulVec y = y) : C = A := by
  have e1 : C * (1 + A) = 1 + A := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec]
    refine h _ ?_
    rw [mulVec_mulVec, Matrix.mul_add, a2, Matrix.mul_one, add_comm]
  have e2 : (1 + A) * C = 1 + A := by
    have := congrArg Matrix.transpose e1
    rwa [transpose_mul, transpose_add, transpose_one, a1, c1] at this
  have e3 : (C - A) * (C - A) = (2 : ℝ) • (C - A) := by
    have f1 : C * A = 1 + A - C := by rw [← e1]; noncomm_ring
    have f2 : A * C = 1 + A - C := by rw [← e2]; noncomm_ring
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, c2, a2, f1, f2, two_smul]
    abel
  refine sub_eq_zero.1 (mat_sq_zero (by rw [transpose_sub, a1, c1]) ?_)
  rw [e3, trace_smul, trace_sub, a3, c3]
  simp

/-- A symmetric involution with x · A x = |x|^2 fixes x. -/
lemma fix_of_dot {A : Mat} (a1 : A.transpose = A) (a2 : A * A = 1) {x : V}
    (h : x ⬝ᵥ A.mulVec x = x ⬝ᵥ x) : A.mulVec x = x := by
  refine sub_eq_zero.1 (vec_zero ?_)
  have e : A.mulVec x ⬝ᵥ A.mulVec x = x ⬝ᵥ x := by
    rw [sdot a1, mulVec_mulVec, a2, one_mulVec]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, e, sdot a1, h]
  ring

section Fib

variable (B : V →ₗ[ℝ] V →ₗ[ℝ] Mat)
  (hs : ∀ u v, B u v = B v u) (ht : ∀ u v, (B u v).transpose = B u v)
  (hq : ∀ u, B u u * B u u = ((u ⬝ᵥ u) * (u ⬝ᵥ u)) • (1 : Mat))
  (hu : ∀ u, (B u u).mulVec u = (u ⬝ᵥ u) • u) (htr : ∀ u, (B u u).trace = 0)
  (hd : ∀ u v, v ⬝ᵥ (B u u).mulVec v = u ⬝ᵥ (B v v).mulVec u)
  (hl : ∀ u v w, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 → u ⬝ᵥ w = 0 → v ⬝ᵥ w = 0 →
    (B u u).mulVec v = v → (B u u).mulVec w = w → (B v v).mulVec w = w)

include hs in
lemma add_sq (u v : V) (r : ℝ) :
    B (u + r • v) (u + r • v) = B u u + (r * r) • B v v + (2 * r) • B u v := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [hs v u, smul_add, smul_smul, two_mul, add_smul]
  abel

include hq in
lemma hq1 {u : V} (h : u ⬝ᵥ u = 1) : B u u * B u u = 1 := by
  rw [hq, h]; simp

lemma normal {u : V} (h : u ≠ 0) : ∃ (r : ℝ) (v : V), r ≠ 0 ∧ v ⬝ᵥ v = 1 ∧ u = r • v := by
  have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    fun e => h (vec_zero e.symm)
  have hs : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine ⟨Real.sqrt (u ⬝ᵥ u), (Real.sqrt (u ⬝ᵥ u))⁻¹ • u, hs, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

include ht hq hu htr hd hl in
lemma fibB {u v : V} (h1 : u ⬝ᵥ u = 1) (h2 : v ⬝ᵥ v = 1) (h3 : u ⬝ᵥ v = 0)
    (h4 : (B u u).mulVec v = v) : B v v = B u u := by
  have h5 : (B v v).mulVec u = u := fix_of_dot (ht v v) (hq1 B hq h2) (by rw [← hd, h4, h2, h1])
  refine inv_eq (ht u u) (ht v v) (hq1 B hq h1) (hq1 B hq h2) (htr u) (htr v) fun y hy => ?_
  have hv : (B v v).mulVec v = v := by rw [hu, h2, one_smul]
  have hu' : (B u u).mulVec u = u := by rw [hu, h1, one_smul]
  have h3' : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, h3]
  obtain ⟨w, hw⟩ : ∃ w, w = y - (u ⬝ᵥ y) • u - (v ⬝ᵥ y) • v := ⟨_, rfl⟩
  have hw1 : (B v v).mulVec w = w := by
    refine hl u v w h1 h2 h3 ?_ ?_ h4 ?_
    · rw [hw, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, h1, h3]; simp
    · rw [hw, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, h2, h3']; simp
    · rw [hw, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, h4, hu', hy]
  have hy' : y = w + (u ⬝ᵥ y) • u + (v ⬝ᵥ y) • v := by rw [hw]; abel
  rw [hy', mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hw1, h5, hv]

include hs ht hq hu htr hd hl in
lemma fibC {u y : V} (h1 : u ⬝ᵥ u = 1) (hy : (B u u).mulVec y = y) :
    B y y = (y ⬝ᵥ y) • B u u := by
  have hu' : (B u u).mulVec u = u := by rw [hu, h1, one_smul]
  obtain ⟨w, hw⟩ : ∃ w, w = y - (u ⬝ᵥ y) • u := ⟨_, rfl⟩
  have huw : u ⬝ᵥ w = 0 := by rw [hw, dotProduct_sub, dotProduct_smul, h1]; simp
  have hBw : (B u u).mulVec w = w := by rw [hw, mulVec_sub, mulVec_smul, hu', hy]
  have hy' : y = (u ⬝ᵥ y) • u + w := by rw [hw]; abel
  by_cases h0 : w = 0
  · rw [h0, add_zero] at hy'
    generalize u ⬝ᵥ y = a at hy'
    subst hy'
    simp only [map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul, h1, smul_smul,
      smul_eq_mul, mul_one]
  obtain ⟨r, v, hr, hv, hwv⟩ := normal h0
  have huv : u ⬝ᵥ v = 0 := by
    rw [hwv, dotProduct_smul, smul_eq_mul] at huw
    exact (mul_eq_zero.1 huw).resolve_left hr
  have hBv : (B u u).mulVec v = v := by
    rw [hwv, mulVec_smul] at hBw
    exact smul_right_injective _ hr hBw
  have e := fibB B ht hq hu htr hd hl h1 hv huv hBv
  have hz : B u v = 0 := by
    have g : ∀ r : ℝ, r * r = 1 → (B u u + B u u + (2 * r) • B u v) * (B u u + B u u + (2 * r) • B u v) = (4 : ℝ) • (1 : Mat) := by
      intro r hr
      have := hq (u + r • v)
      rw [add_sq B hs, e, hr, one_smul] at this
      rw [this]
      congr 1
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, hv, huv,
        dotProduct_comm v u, smul_eq_mul]
      linear_combination (r * r + 3) * hr
    have g1 := g 1 (by norm_num)
    have g2 := g (-1) (by norm_num)
    have e2 := hq1 B hq h1
    refine mat_sq_zero (ht u v) ?_
    have g3 : (8 : ℝ) • (B u u * B u u) + (8 : ℝ) • (B u v * B u v) = (8 : ℝ) • (1 : Mat) := by
      have := congrArg₂ (· + ·) g1 g2
      rw [← add_smul] at this
      norm_num at this
      rw [← this]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_smul]
      module
    rw [e2] at g3
    have g4 : (8 : ℝ) • (B u v * B u v) = 0 := by
      simpa using g3
    rw [(smul_eq_zero.1 g4).resolve_left (by norm_num)]
    simp
  rw [hwv] at hy'
  generalize u ⬝ᵥ y = a at hy'
  subst hy'
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs v u, hz, e,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, hv, huv,
    dotProduct_comm v u, smul_eq_mul, smul_zero]
  module

include hs ht hq hu htr hd hl in
lemma fibC' {u y : V} (hy : (B u u).mulVec y = (u ⬝ᵥ u) • y) :
    (u ⬝ᵥ u) • B y y = (y ⬝ᵥ y) • B u u := by
  by_cases h0 : u = 0
  · subst h0; simp
  obtain ⟨r, v, hr, hv, rfl⟩ := normal h0
  simp only [map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul,
    mul_one, smul_mulVec, smul_smul] at hy ⊢
  have := fibC B hs ht hq hu htr hd hl hv (smul_right_injective _ (mul_ne_zero hr hr) hy)
  rw [this, smul_smul, mul_comm]

include hs ht hq hu htr hd hl in
lemma fibD {a b : V} (h1 : a ⬝ᵥ a = 1) (hb : (B a a).mulVec b = -b) :
    B b b = -((b ⬝ᵥ b) • B a a) := by
  by_cases h0 : b = 0
  · subst h0; simp
  obtain ⟨r, v, hr, hv, rfl⟩ := normal h0
  have hBv : (B a a).mulVec v = -v := by
    rw [mulVec_smul, ← smul_neg] at hb
    exact smul_right_injective _ hr hb
  have e : -B v v = B a a := by
    refine inv_eq (ht a a) (by rw [transpose_neg, ht]) (hq1 B hq h1)
      (by rw [neg_mul_neg, hq1 B hq hv]) (htr a) (by rw [trace_neg, htr, neg_zero]) fun y hy => ?_
    refine fix_of_dot (by rw [transpose_neg, ht]) (by rw [neg_mul_neg, hq1 B hq hv]) ?_
    rw [neg_mulVec, dotProduct_neg, hd v y, fibC B hs ht hq hu htr hd hl h1 hy, smul_mulVec, hBv,
      dotProduct_smul, dotProduct_neg, hv]
    simp
  simp only [map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul,
    mul_one, smul_smul, ← e, smul_neg, neg_neg]

include ht hq hu hs htr hd hl in
lemma fibE {a b : V} (h1 : a ⬝ᵥ a = 1) (hb : (B a a).mulVec b = -b) :
    a ⬝ᵥ b = 0 ∧ B a b * B a b = (b ⬝ᵥ b) • (1 : Mat) ∧ B a a * B a b = -(B a b * B a a) := by
  have ha : (B a a).mulVec a = a := by rw [hu, h1, one_smul]
  have hab : a ⬝ᵥ b = 0 := by
    have := sdot (ht a a) a b
    rw [ha, hb, dotProduct_neg] at this
    linarith
  have hD := fibD B hs ht hq hu htr hd hl h1 hb
  have e2 := hq1 B hq h1
  obtain ⟨β, hβ⟩ : ∃ β, β = b ⬝ᵥ b := ⟨_, rfl⟩
  rw [← hβ] at hD ⊢
  have g : ∀ r : ℝ, (1 - r * r * β) ^ 2 • (1 : Mat) + (4 * r * r) • (B a b * B a b) +
      (2 * r * (1 - r * r * β)) • (B a a * B a b + B a b * B a a) =
      (1 + r * r * β) ^ 2 • (1 : Mat) := by
    intro r
    have := hq (a + r • b)
    rw [add_sq B hs, hD] at this
    have e3 : (a + r • b) ⬝ᵥ (a + r • b) = 1 + r * r * β := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, hab,
        dotProduct_comm b a, smul_eq_mul, hβ]
      ring
    rw [e3, ← pow_two (1 + r * r * β)] at this
    rw [← this]
    have e4 : B a a + (r * r) • -(β • B a a) + (2 * r) • B a b =
        (1 - r * r * β) • B a a + (2 * r) • B a b := by module
    rw [e4]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e2]
    module
  refine ⟨hab, ?_, ?_⟩
  · have g1 := g 1
    have g2 := g (-1)
    have : (8 : ℝ) • (B a b * B a b) = (8 : ℝ) • (β • (1 : Mat)) := by
      linear_combination (norm := module) g1 + g2
    exact smul_right_injective _ (by norm_num : (8 : ℝ) ≠ 0) this
  · have k : ∀ r : ℝ, (4 * r * (1 - r * r * β)) • (B a a * B a b + B a b * B a a) = 0 := by
      intro r
      linear_combination (norm := module) g r - g (-r)
    rw [← add_eq_zero_iff_eq_neg]
    by_cases hb1 : β = 1
    · have := k 2
      rw [hb1] at this
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    · have := k 1
      refine (smul_eq_zero.1 this).resolve_left ?_
      intro h
      exact hb1 (by linarith)

include ht hq hu hs htr hd hl in
/-- All values are combinations of B a a and the B a b with b in the -1 space. -/
lemma fibF {a : V} (h1 : a ⬝ᵥ a = 1) (u : V) :
    ∃ (c : ℝ) (b : V), (B a a).mulVec b = -b ∧ B u u = c • B a a + B a b := by
  obtain ⟨E, hE⟩ : ∃ E, E = B a a := ⟨_, rfl⟩
  have e2 : E * E = 1 := by rw [hE]; exact hq1 B hq h1
  have ha : E.mulVec a = a := by rw [hE, hu, h1, one_smul]
  obtain ⟨p, hp⟩ : ∃ p, p = (1 / 2 : ℝ) • (u + E.mulVec u) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (1 / 2 : ℝ) • (u - E.mulVec u) := ⟨_, rfl⟩
  have hpm : u = p + m := by rw [hp, hm]; module
  have hEp : E.mulVec p = p := by
    rw [hp, mulVec_smul, mulVec_add, mulVec_mulVec, e2, one_mulVec, add_comm]
  have hEm : E.mulVec m = -m := by
    rw [hm, mulVec_smul, mulVec_sub, mulVec_mulVec, e2, one_mulVec]; module
  by_cases h0 : p = 0
  · rw [h0, zero_add] at hpm
    refine ⟨-(m ⬝ᵥ m), 0, by simp, ?_⟩
    rw [hpm, fibD B hs ht hq hu htr hd hl h1 (by rw [← hE]; exact hEm)]
    simp
  have hBp : B p p = (p ⬝ᵥ p) • E := by
    rw [hE]; exact fibC B hs ht hq hu htr hd hl h1 (by rw [← hE]; exact hEp)
  have hBm : B m m = -((m ⬝ᵥ m) • E) := by
    rw [hE]; exact fibD B hs ht hq hu htr hd hl h1 (by rw [← hE]; exact hEm)
  have hpp : p ⬝ᵥ p ≠ 0 := fun h => h0 (vec_zero h)
  have hanti : E * B p m = -(B p m * E) ∧ p ⬝ᵥ m = 0 := by
    obtain ⟨r, v, hr, hv, hrv⟩ := normal h0
    have hEv : B v v = E := by
      have := hBp
      rw [hrv] at this
      simp only [map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul,
        mul_one, smul_smul] at this
      exact smul_right_injective _ (mul_ne_zero hr hr) this
    obtain ⟨f1, -, f3⟩ := fibE B hs ht hq hu htr hd hl (a := v) (b := m) hv (by rw [hEv]; exact hEm)
    rw [hrv, map_smul, LinearMap.smul_apply, smul_dotProduct, f1, Matrix.mul_smul, Matrix.smul_mul,
      ← hEv, f3]
    simp
  have hBu : B u u = (p ⬝ᵥ p - m ⬝ᵥ m) • E + (2 : ℝ) • B p m := by
    have := add_sq B hs p m 1
    rw [one_smul, ← hpm, hBp, hBm] at this
    rw [this]; module
  have huu : u ⬝ᵥ u = p ⬝ᵥ p + m ⬝ᵥ m := by
    rw [hpm, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm m p, hanti.2]; ring
  obtain ⟨b, hb⟩ : ∃ b, b = (2 : ℝ) • (B p m).mulVec a := ⟨_, rfl⟩
  have hEb : E.mulVec b = -b := by
    rw [hb, mulVec_smul, mulVec_mulVec, hanti.1, neg_mulVec, ← mulVec_mulVec, ha, smul_neg]
  obtain ⟨y, hy⟩ : ∃ y, y = (2 * (p ⬝ᵥ p)) • a + b := ⟨_, rfl⟩
  have hy' : y = (u ⬝ᵥ u) • a + (B u u).mulVec a := by
    rw [hy, hBu, huu, add_mulVec, smul_mulVec, smul_mulVec, ha, hb]; module
  have hyu : (B u u).mulVec y = (u ⬝ᵥ u) • y := by
    rw [hy', mulVec_add, mulVec_mulVec, hq, mulVec_smul, smul_mulVec, one_mulVec]; module
  have hC := fibC' B hs ht hq hu htr hd hl hyu
  have hab := (fibE B hs ht hq hu htr hd hl h1 (b := b) (by rw [← hE]; exact hEb)).1
  have hyy : y ⬝ᵥ y ≠ 0 := by
    intro h
    have h2 := congrArg (fun x => a ⬝ᵥ x) (vec_zero h)
    simp only [hy, dotProduct_add, dotProduct_smul, h1, hab, dotProduct_zero, smul_eq_mul] at h2
    apply hpp; linarith
  have hBy : B y y = ((2 * (p ⬝ᵥ p)) ^ 2 - b ⬝ᵥ b) • E + (4 * (p ⬝ᵥ p)) • B a b := by
    rw [hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs b a, ← hE,
      fibD B hs ht hq hu htr hd hl h1 (b := b) (by rw [← hE]; exact hEb)]
    module
  refine ⟨(y ⬝ᵥ y)⁻¹ * (u ⬝ᵥ u) * ((2 * (p ⬝ᵥ p)) ^ 2 - b ⬝ᵥ b),
    ((y ⬝ᵥ y)⁻¹ * (u ⬝ᵥ u) * (4 * (p ⬝ᵥ p))) • b, ?_, ?_⟩
  · rw [← hE, mulVec_smul, hEb, smul_neg]
  · have : B u u = (y ⬝ᵥ y)⁻¹ • ((y ⬝ᵥ y) • B u u) := by
      rw [smul_smul, inv_mul_cancel₀ hyy, one_smul]
    rw [this, ← hC, hBy, map_smul, ← hE]
    module

end Fib

section Cliff9

variable {S : Fin 9 → Mat} (s1 : ∀ s, (S s).transpose = S s) (s2 : ∀ s, S s * S s = 1)
  (s3 : ∀ s t, s ≠ t → S s * S t = -(S t * S s))

include s2 s3 in
lemma sq_sum (c : Fin 9 → ℝ) :
    (∑ s, c s • S s) * (∑ s, c s • S s) = (∑ s, c s * c s) • (1 : Mat) := by
  have e : (∑ s, c s • S s) * (∑ s, c s • S s) = ∑ s, ∑ t, (c s * c t) • (S s * S t) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e2 : (∑ s, c s • S s) * (∑ s, c s • S s) = ∑ s, ∑ t, (c s * c t) • (S t * S s) := by
    rw [e, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [mul_comm]
  have e3 : (2 : ℝ) • ((∑ s, c s • S s) * (∑ s, c s • S s)) =
      (2 : ℝ) • ((∑ s, c s * c s) • (1 : Mat)) := by
    rw [two_smul]
    nth_rewrite 1 [e]
    rw [e2, ← Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single s]
    · rw [s2, two_smul]
    · intro t _ hts
      rw [s3 s t (Ne.symm hts), smul_neg, neg_add_cancel]
    · simp
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) e3

include s1 s2 s3 in
/-- The coefficients are forced to be the quadratic forms of the S_s. -/
lemma coeff {A : Mat} {u : V} (c : Fin 9 → ℝ) (hA : A = ∑ s, c s • S s)
    (h1 : A * A = ((u ⬝ᵥ u) * (u ⬝ᵥ u)) • (1 : Mat)) (h2 : A.mulVec u = (u ⬝ᵥ u) • u) :
    A = ∑ s, ((S s).mulVec u ⬝ᵥ u) • S s := by
  obtain ⟨n, hn⟩ : ∃ n, n = u ⬝ᵥ u := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  rw [← hn] at h1 h2
  have entry : ∀ x y : ℝ, x • (1 : Mat) = y • (1 : Mat) → x = y := fun x y h => by
    have := congrFun (congrFun h 0) 0
    simpa using this
  have c1 : ∑ s, c s * c s = n * n := entry _ _ (by rw [← sq_sum s2 s3 c, ← hA, h1])
  have dotq : ∀ d : Fin 9 → ℝ, (∑ s, d s • S s).mulVec u ⬝ᵥ u =
      ∑ s, d s * ((S s).mulVec u ⬝ᵥ u) := fun d => by
    rw [sum_mulVec, sum_dotProduct]
    exact Finset.sum_congr rfl fun s _ => by rw [smul_mulVec, smul_dotProduct, smul_eq_mul]
  have c2 : ∑ s, c s * ((S s).mulVec u ⬝ᵥ u) = n * n := by
    rw [← dotq, ← hA, h2, smul_dotProduct, ← hn, smul_eq_mul]
  obtain ⟨q, hq⟩ : ∃ q : Fin 9 → ℝ, q = fun s => (S s).mulVec u ⬝ᵥ u := ⟨_, rfl⟩
  have hq' : ∀ s, (S s).mulVec u ⬝ᵥ u = q s := fun s => by rw [hq]
  simp only [hq'] at c2 dotq ⊢
  have c3 : ∑ s, q s * q s ≤ n * n := by
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ∑ s, q s * q s := ⟨_, rfl⟩
    have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (q i)
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ s, q s • S s := ⟨_, rfl⟩
    have g1 : Q * Q = ρ • (1 : Mat) := by rw [hQ, hρ, sq_sum s2 s3]
    have g2 : Q.mulVec u ⬝ᵥ u = ρ := by rw [hQ, dotq, hρ]
    have gt : Q.transpose = Q := by
      rw [hQ, transpose_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [transpose_smul, s1]
    have g3 : Q.mulVec u ⬝ᵥ Q.mulVec u = ρ * n := by
      rw [sdot gt, mulVec_mulVec, g1, smul_mulVec, one_mulVec, dotProduct_smul, hn, smul_eq_mul]
    have g4 : 0 ≤ (n • Q.mulVec u - ρ • u) ⬝ᵥ (n • Q.mulVec u - ρ • u) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have g5 : (n • Q.mulVec u - ρ • u) ⬝ᵥ (n • Q.mulVec u - ρ • u) = n * ρ * (n * n - ρ) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, g3,
        g2, dotProduct_comm u (Q.mulVec u), ← hn]
      ring
    rw [← hρ]
    by_contra hlt
    push Not at hlt
    have hρp : 0 < ρ := lt_of_le_of_lt (mul_self_nonneg n) hlt
    rcases hn0.eq_or_lt with h0 | h0
    · have hu0 : u = 0 := vec_zero (by rw [← hn, ← h0])
      rw [hu0] at g2
      simp at g2
      linarith
    · rw [g5] at g4
      have := mul_pos (mul_pos h0 hρp) (sub_pos.2 hlt)
      nlinarith
  have c4 : ∑ s, (c s - q s) * (c s - q s) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun s _ => mul_self_nonneg _)
    have : ∑ s, (c s - q s) * (c s - q s) =
        ∑ s, c s * c s - 2 * ∑ s, c s * q s + ∑ s, q s * q s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [this, c1, c2]
    linarith
  rw [hA]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_self_nonneg (c s - q s)).1 c4 s
    (Finset.mem_univ s)
  rw [sub_eq_zero.1 (mul_self_eq_zero.1 this)]

include s1 in
/-- Polarization of the identity sum_s (S_s u · u) S_s u = |u|^2 u. -/
lemma polar9 (h : ∀ u : V, ∑ s, ((S s).mulVec u ⬝ᵥ u) • (S s).mulVec u = (u ⬝ᵥ u) • u) (u v : V) :
    (2 : ℝ) • ∑ s, ((S s).mulVec u ⬝ᵥ v) • (S s).mulVec u +
      ∑ s, ((S s).mulVec u ⬝ᵥ u) • (S s).mulVec v = (2 * (u ⬝ᵥ v)) • u + (u ⬝ᵥ u) • v := by
  have h1 := h (u + v)
  have h2 := h (u - v)
  have h3 := h v
  have hc : ∀ s, (S s).mulVec v ⬝ᵥ u = (S s).mulVec u ⬝ᵥ v := fun s => by
    rw [sdot (s1 s), dotProduct_comm]
  have e : ∑ s, ((S s).mulVec (u + v) ⬝ᵥ (u + v)) • (S s).mulVec (u + v) -
      ∑ s, ((S s).mulVec (u - v) ⬝ᵥ (u - v)) • (S s).mulVec (u - v) -
      (2 : ℝ) • ∑ s, ((S s).mulVec v ⬝ᵥ v) • (S s).mulVec v =
      (2 : ℝ) • ((2 : ℝ) • ∑ s, ((S s).mulVec u ⬝ᵥ v) • (S s).mulVec u +
      ∑ s, ((S s).mulVec u ⬝ᵥ u) • (S s).mulVec v) := by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
      dotProduct_sub, hc]
    module
  rw [h1, h2, h3] at e
  refine smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) ?_
  simp only
  rw [← e]
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm v u]
  module

end Cliff9

/-- An orthonormal basis of the -1 space of a symmetric involution of trace zero. -/
lemma basis8 {E : Mat} (e1 : E.transpose = E) (e2 : E * E = 1) (e3 : E.trace = 0) :
    ∃ b : Fin 8 → V, (∀ i, E.mulVec (b i) = -b i) ∧
      (∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) ∧
      ∀ x : V, E.mulVec x = -x → x = ∑ i, (b i ⬝ᵥ x) • b i := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Mat, Q = (1 / 2 : ℝ) • (1 - E) := ⟨_, rfl⟩
  have q1 : Q.transpose = Q := by rw [hQ, transpose_smul, transpose_sub, transpose_one, e1]
  have q2 : Q * Q = Q := by
    rw [hQ, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e2]
    simp only [Matrix.one_mul, Matrix.mul_one]
    module
  have q3 : Q.rank = 8 := by
    have := rank_proj q1 q2
    rw [hQ, trace_smul, trace_sub, e3, trace_one, Fintype.card_fin, ← hQ] at this
    norm_num at this
    exact_mod_cast this
  have qE : ∀ x : V, E.mulVec x = -x ↔ Q.mulVec x = x := by
    intro x
    rw [hQ, smul_mulVec, sub_mulVec, one_mulVec]
    constructor
    · intro h; rw [h]; module
    · intro h
      have : E.mulVec x = x - (2 : ℝ) • ((1 / 2 : ℝ) • (x - E.mulVec x)) := by module
      rw [this, h]; module
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 16)) :=
    LinearMap.range (Matrix.toEuclideanLin Q)
  have hU : Module.finrank ℝ U = 8 := by
    rw [← q3, Matrix.rank_eq_finrank_range_toLin Q (EuclideanSpace.basisFun _ ℝ).toBasis
      (EuclideanSpace.basisFun _ ℝ).toBasis]
    rfl
  let o := (stdOrthonormalBasis ℝ U).reindex (finCongr hU)
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 16), x ∈ U ↔ Q.mulVec x.ofLp = x.ofLp := by
    intro x
    constructor
    · rintro ⟨z, rfl⟩
      simp only [Matrix.toLpLin_apply]
      rw [mulVec_mulVec, q2]
    · intro h
      exact ⟨x, by rw [Matrix.toLpLin_apply, h]⟩
  have hin : ∀ x y : EuclideanSpace ℝ (Fin 16), inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp
  refine ⟨fun i => (o i : EuclideanSpace ℝ (Fin 16)).ofLp, fun i => (qE _).2 ((hmem _).1 (o i).2),
    fun i j => ?_, fun x hx => ?_⟩
  · have := orthonormal_iff_ite.1 o.orthonormal i j
    rw [← hin]
    exact this
  · have hx' : WithLp.toLp 2 x ∈ U := (hmem _).2 ((qE x).1 hx)
    have := o.sum_repr ⟨_, hx'⟩
    have h2 := congrArg (fun z : U => (z : EuclideanSpace ℝ (Fin 16)).ofLp) this
    simp only at h2
    conv_lhs => rw [← h2]
    rw [Submodule.coe_sum, WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, WithLp.ofLp_smul, o.repr_apply_apply, Submodule.coe_inner, hin]

/-- The nine symmetric matrices of a splitting of the sphere. -/
lemma nine (B : V →ₗ[ℝ] V →ₗ[ℝ] Mat)
    (hs : ∀ u v, B u v = B v u) (ht : ∀ u v, (B u v).transpose = B u v)
    (hq : ∀ u, B u u * B u u = ((u ⬝ᵥ u) * (u ⬝ᵥ u)) • (1 : Mat))
    (hu : ∀ u, (B u u).mulVec u = (u ⬝ᵥ u) • u) (htr : ∀ u, (B u u).trace = 0)
    (hd : ∀ u v, v ⬝ᵥ (B u u).mulVec v = u ⬝ᵥ (B v v).mulVec u)
    (hl : ∀ u v w, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 → u ⬝ᵥ w = 0 → v ⬝ᵥ w = 0 →
      (B u u).mulVec v = v → (B u u).mulVec w = w → (B v v).mulVec w = w) :
    ∃ S : Fin 9 → Mat, (∀ s, (S s).transpose = S s) ∧ (∀ s, S s * S s = 1) ∧
      (∀ s t, s ≠ t → S s * S t = -(S t * S s)) ∧
      ∀ u, B u u = ∑ s, ((S s).mulVec u ⬝ᵥ u) • S s := by
  obtain ⟨a, h1⟩ : ∃ a : V, a ⬝ᵥ a = 1 := ⟨Pi.single 0 1, by simp⟩
  obtain ⟨b, b1, b2, b3⟩ := basis8 (ht a a) (hq1 B hq h1) (htr a)
  have key := fun x hx => fibE B hs ht hq hu htr hd hl (a := a) (b := x) h1 hx
  obtain ⟨S, hS⟩ : ∃ S : Fin 9 → Mat, S = Fin.cons (B a a) fun i => B a (b i) := ⟨_, rfl⟩
  have s1 : ∀ s, (S s).transpose = S s := by
    rw [hS]
    refine Fin.cases ?_ fun s => ?_
    · simpa using ht a a
    · simpa using ht a (b s)
  have s2 : ∀ s, S s * S s = 1 := by
    rw [hS]
    refine Fin.cases ?_ fun s => ?_
    · simpa using hq1 B hq h1
    · have := (key _ (b1 s)).2.1
      rw [b2, if_pos rfl, one_smul] at this
      simpa using this
  have s3 : ∀ s t, s ≠ t → S s * S t = -(S t * S s) := by
    rw [hS]
    refine Fin.cases ?_ fun s => ?_
    · refine Fin.cases (fun h => absurd rfl h) fun t _ => ?_
      simpa using (key _ (b1 t)).2.2
    · refine Fin.cases (fun _ => ?_) fun t h => ?_
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [(key _ (b1 s)).2.2, neg_neg]
      · have hst : s ≠ t := fun h' => h (by rw [h'])
        simp only [Fin.cons_succ]
        have k1 := (key _ (b1 s)).2.1
        have k2 := (key _ (b1 t)).2.1
        have k3 := (key (b s + b t) (by rw [mulVec_add, b1, b1]; abel)).2.1
        have e : (b s + b t) ⬝ᵥ (b s + b t) = 2 := by
          simp only [add_dotProduct, dotProduct_add, b2, if_pos, if_neg hst, if_neg hst.symm]
          norm_num
        rw [b2, if_pos rfl] at k1 k2
        rw [e, map_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, k1, k2] at k3
        rw [← add_eq_zero_iff_eq_neg]
        linear_combination (norm := module) k3
  refine ⟨S, s1, s2, s3, fun u => ?_⟩
  obtain ⟨c, x, hx, hc⟩ := fibF B hs ht hq hu htr hd hl h1 u
  refine coeff s1 s2 s3 (Fin.cons c fun i => b i ⬝ᵥ x) ?_ (hq u) (hu u)
  rw [hc, Fin.sum_univ_succ, hS]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  conv_lhs => rw [b3 x hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2
open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2 Matrix in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro R r1 r2 r3 hP hline
  obtain ⟨P, hPdef⟩ : ∃ P : V → Mat, P = fun u => (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) :=
    ⟨_, rfl⟩
  have hPu : ∀ u, (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) = P u := fun u => by rw [hPdef]
  have psym : ∀ u, (P u).transpose = P u := fun u => by rw [hPdef]; exact jac_symm r1 r2 r3 u
  have pself : ∀ u, (P u).mulVec u = 0 := fun u => by rw [hPdef]; exact jac_self r1 u
  have pdual : ∀ u v, v ⬝ᵥ (P u).mulVec v = u ⬝ᵥ (P v).mulVec u := by
    intro u v
    rw [hPdef]
    simp only [mulVec, dotProduct, of_apply, Finset.mul_sum, Finset.sum_mul]
    -- v_l u_j u_k v_i R i j k l against u_l v_j v_k u_i R i j k l
    calc ∑ l, ∑ i, ∑ j, ∑ k, v l * (u j * u k * R i j k l * v i)
        = ∑ l, ∑ i, ∑ j, ∑ k, u k * (v i * v l * R j i l k * u j) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [r1 i j k l, r2 j i k l]; ring
      _ = ∑ i, ∑ l, ∑ j, ∑ k, u k * (v i * v l * R j i l k * u j) := Finset.sum_comm
      _ = ∑ i, ∑ l, ∑ k, ∑ j, u k * (v i * v l * R j i l k * u j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ l, ∑ j, u k * (v i * v l * R j i l k * u j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, u k * (v i * v l * R j i l k * u j) := Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, u k * (v i * v l * R j i l k * u j) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, ∑ l, u k * (v i * v l * R j i l k * u j) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have psmul : ∀ (r : ℝ) u, P (r • u) = (r * r) • P u := by
    intro r u
    rw [hPdef]
    ext l i
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [hPu] at hP hline
  have psq : ∀ u, P u * P u = (u ⬝ᵥ u) • P u ∧ (P u).trace = 7 * (u ⬝ᵥ u) := by
    intro u
    by_cases h0 : u = 0
    · have : P u = 0 := by
        have := psmul 0 u
        rw [h0] at this ⊢
        simpa using this
      rw [this, h0]; simp
    · obtain ⟨r, v, hr, hv, rfl⟩ := normal h0
      obtain ⟨a1, a2⟩ := hP v hv
      rw [psmul, Matrix.smul_mul, Matrix.mul_smul, a1, trace_smul, a2, smul_dotProduct,
        dotProduct_smul, hv]
      simp only [smul_smul, smul_eq_mul, mul_one]
      exact ⟨trivial, by ring⟩
  obtain ⟨B, hB⟩ : ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] Mat, ∀ u v l i, B u v l i =
      ∑ j, ∑ k, u j * v k * (R i j k l + R i k j l) + (u l * v i + v l * u i) -
        (∑ x, u x * v x) * (1 : Mat) l i := by
    refine ⟨LinearMap.mk₂ ℝ (fun u v => Matrix.of fun l i =>
      ∑ j, ∑ k, u j * v k * (R i j k l + R i k j l) + (u l * v i + v l * u i) -
        (∑ x, u x * v x) * (1 : Mat) l i) ?_ ?_ ?_ ?_, fun u v l i => rfl⟩
    · intro u u' v; ext l i
      simp only [of_apply, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
    · intro c u v; ext l i
      simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]; ring
    · intro u v v'; ext l i
      simp only [of_apply, Matrix.add_apply, Pi.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib]; ring
    · intro c u v; ext l i
      simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
        mul_assoc, ← Finset.mul_sum]; ring
  have hBB : ∀ u, B u u = (2 : ℝ) • P u + (2 : ℝ) • vecMulVec u u - (u ⬝ᵥ u) • (1 : Mat) := by
    intro u
    ext l i
    have e : ∑ j, ∑ k, u j * u k * (R i j k l + R i k j l) = 2 * ∑ j, ∑ k, u j * u k * R i j k l := by
      simp only [mul_add, Finset.sum_add_distrib]
      have : ∑ j, ∑ k, u j * u k * R i k j l = ∑ j, ∑ k, u j * u k * R i j k l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [this]; ring
    rw [hB, e, hPdef]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, vecMulVec_apply,
      smul_eq_mul, dotProduct]
    ring
  have hs : ∀ u v, B u v = B v u := by
    intro u v
    ext l i
    rw [hB, hB, Finset.sum_comm]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      · ring
    · congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have ht1 : ∀ u, (B u u).transpose = B u u := fun u => by
    rw [hBB, transpose_sub, transpose_add, transpose_smul, transpose_smul, transpose_smul, psym,
      transpose_vecMulVec, transpose_one]
  have ht : ∀ u v, (B u v).transpose = B u v := by
    intro u v
    have h1 := ht1 (u + v)
    simp only [map_add, LinearMap.add_apply, transpose_add, ht1, hs v u] at h1
    have : (2 : ℝ) • (B u v).transpose = (2 : ℝ) • B u v := by
      linear_combination (norm := module) h1
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) this
  have hu : ∀ u, (B u u).mulVec u = (u ⬝ᵥ u) • u := by
    intro u
    rw [hBB, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, pself, vecMulVec_mulVec,
      one_mulVec, op_smul_eq_smul]
    module
  have hq : ∀ u, B u u * B u u = ((u ⬝ᵥ u) * (u ⬝ᵥ u)) • (1 : Mat) := by
    intro u
    have p0 : vecMul u (P u) = 0 := by rw [← mulVec_transpose, psym, pself]
    have m1 : P u * vecMulVec u u = 0 := by rw [mul_vecMulVec, pself, zero_vecMulVec]
    have m2 : vecMulVec u u * P u = 0 := by rw [vecMulVec_mul, p0, vecMulVec_zero]
    have m3 : vecMulVec u u * vecMulVec u u = (u ⬝ᵥ u) • vecMulVec u u := by
      ext x y
      rw [vecMulVec_mul_vecMulVec]
      simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      try ring
    rw [hBB]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, (psq u).1, m1, m2, m3, Matrix.one_mul, Matrix.mul_one]
    module
  have htr : ∀ u, (B u u).trace = 0 := by
    intro u
    rw [hBB, trace_sub, trace_add, trace_smul, trace_smul, trace_smul, (psq u).2, trace_vecMulVec,
      trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    push_cast
    ring
  have hd : ∀ u v, v ⬝ᵥ (B u u).mulVec v = u ⬝ᵥ (B v v).mulVec u := by
    intro u v
    simp only [hBB, sub_mulVec, add_mulVec, smul_mulVec, vecMulVec_mulVec, one_mulVec,
      op_smul_eq_smul, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, pdual u v,
      dotProduct_comm v u]
    ring
  have h1P : ∀ u v, u ⬝ᵥ u = 1 → u ⬝ᵥ v = 0 → ((B u u).mulVec v = v ↔ (P u).mulVec v = v) := by
    intro u v h1 h2
    have e : (B u u).mulVec v = (2 : ℝ) • (P u).mulVec v - v := by
      rw [hBB, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec,
        one_mulVec, op_smul_eq_smul, h1, h2]
      module
    rw [e]
    constructor
    · intro h
      have : (P u).mulVec v = (1 / 2 : ℝ) • ((2 : ℝ) • (P u).mulVec v - v) + (1 / 2 : ℝ) • v := by
        module
      rw [this, h]; module
    · intro h; rw [h]; module
  have hl : ∀ u v w, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 → u ⬝ᵥ w = 0 → v ⬝ᵥ w = 0 →
      (B u u).mulVec v = v → (B u u).mulVec w = w → (B v v).mulVec w = w :=
    fun u v w a1 a2 a3 a4 a5 a6 a7 => (h1P v w a2 a5).2
      (hline u v w a1 a2 a5 ((h1P u v a1 a3).1 a6) ((h1P u w a1 a4).1 a7))
  obtain ⟨S, s1, s2, s3, s4⟩ := nine B hs ht hq hu htr hd hl
  refine ⟨S, s1, s2, s3, fun i j k l => ?_⟩
  have hSx : ∀ s x y, S s y x = S s x y := fun s x y => congrFun (congrFun (s1 s) x) y
  have hpol := polar9 s1 fun u => by
    rw [← hu u, s4 u, sum_mulVec]
    exact Finset.sum_congr rfl fun s _ => by rw [smul_mulVec]
  have hJ : ∀ u : V, ∑ x, u x * u x = 1 → ∀ l i, ∑ j, ∑ k, u j * u k * R i j k l =
      2 / 3 * ((1 : Mat) l i - u l * u i) + 1 / 3 * ∑ s, (((S s).mulVec u ⬝ᵥ u) * S s l i -
        (S s).mulVec u l * (S s).mulVec u i) := by
    intro u h1 l i
    have h1' : u ⬝ᵥ u = 1 := h1
    have g1 : B u u l i = ∑ s, ((S s).mulVec u ⬝ᵥ u) * S s l i := by
      rw [s4 u, Matrix.sum_apply]; rfl
    have g2 := congrFun (hpol u (Pi.single i 1)) l
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, dotProduct_single_one,
      mulVec_single_one, col_apply, h1', one_mul] at g2
    have g3 := congrFun (congrFun (hBB u) l) i
    rw [hPdef] at g3
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, vecMulVec_apply,
      smul_eq_mul, h1', one_mul] at g3
    have g4 : (Pi.single i 1 : V) l = (1 : Mat) l i := by
      simp [Pi.single_apply, one_apply]
    rw [g4] at g2
    have g5 : ∑ s, (S s).mulVec u l * (S s).mulVec u i =
        ∑ s, (S s).mulVec u i * (S s).mulVec u l := Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [Finset.sum_sub_distrib, g5]
    rw [g1] at g3
    linarith
  refine sub_eq_zero.1 (zero_of_jacobi_zero (D := fun i j k l => R i j k l -
    (2 / 3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      1 / 3 * ∑ s, (S s i l * S s j k - S s j l * S s i k))) ?_ ?_ ?_ i j k l)
  · intro i j k l
    have e : ∑ s, (S s j l * S s i k - S s i l * S s j k) =
        -∑ s, (S s i l * S s j k - S s j l * S s i k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [e]
    linarith [r1 i j k l]
  · intro i j k l
    have e : ∑ s, (S s i l * S s j k - S s j l * S s i k) +
        ∑ s, (S s j l * S s k i - S s k l * S s j i) +
        ∑ s, (S s k l * S s i j - S s i l * S s k j) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hSx s i k, hSx s i j, hSx s j k]; ring
    have e0 := t0_sym.2.2 i j k l
    linarith [r3 i j k l]
  · intro u h1 i l
    have a1 := hJ u h1 l i
    rw [← cay_jac S s1 h1 l i, ← sub_eq_zero, ← Finset.sum_sub_distrib] at a1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) a1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
