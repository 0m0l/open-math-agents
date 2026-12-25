import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
Dimension 16, at least four tangent Jacobi eigenvalues, the large eigenvalue (multiplicity at least
seven) lies strictly between two others.

This file proves the case in which, on one side of the large eigenvalue, every multiplicity is at
most two. It uses a polynomial factor of each projection of rank one (H1) and of rank two (H2).
H3 is the case in which both sides have a multiplicity of at least three.

Proof.
* Shift by the large eigenvalue. The Jacobi operator T has constant rank at most eight and both signs.
* Over the rational functions T is congruent to a constant diagonal form with entries 1 and -1.
* The factors in H1 and H2 have odd degree. So they give, for each negative entry, a rational vector
  e with e^T T e = -1. Reflections cancel these vectors against the negative entries.
* So the absolute value of T is a sum of at most eight squares of rational functions. For a small
  real number h, the matrix T^2 - h N T is then N times such a sum, where N is the squared norm.
* On the null cone a sum of at most eight squares is zero only if each term is zero. So N divides
  T^2 - h N T. The quotient is positive with distinct eigenvalues, and the descent of the extreme
  case shows that the spectral projections are quadratic.

The lemmas in the namespace Cas are adapted from the merged proof of
PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2 by @lettucrisp.
-/
-- Credit: @bigdegenenergy, @lettucrisp

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-- A spectral projection of rank one has a polynomial factor of odd degree: up to an odd power of
the squared norm it is C C^T, where the columns of C are orthogonal and of the same length. -/
def H1 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧
        (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    ∀ t ∈ σ, m t = 1 →
    ∃ (d : ℕ) (C : Matrix (Fin 16) (Fin 1) (MvPolynomial (Fin 16) ℝ)),
      ∀ (r : ℝ) (v : Fin 16 → ℝ), ∑ i, v i * v i = 1 →
        (C.map (MvPolynomial.eval (r • v))) * (C.map (MvPolynomial.eval (r • v))).transpose =
          ((r * r) ^ (2 * d + 1)) • E t v ∧
        (C.map (MvPolynomial.eval (r • v))).transpose * (C.map (MvPolynomial.eval (r • v))) =
          ((r * r) ^ (2 * d + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- A spectral projection of rank two has a polynomial factor of odd degree: up to an odd power of
the squared norm it is C C^T, where the columns of C are orthogonal and of the same length. -/
def H2 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧
        (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    ∀ t ∈ σ, m t = 2 →
    ∃ (d : ℕ) (C : Matrix (Fin 16) (Fin 2) (MvPolynomial (Fin 16) ℝ)),
      ∀ (r : ℝ) (v : Fin 16 → ℝ), ∑ i, v i * v i = 1 →
        (C.map (MvPolynomial.eval (r • v))) * (C.map (MvPolynomial.eval (r • v))).transpose =
          ((r * r) ^ (2 * d + 1)) • E t v ∧
        (C.map (MvPolynomial.eval (r • v))).transpose * (C.map (MvPolynomial.eval (r • v))) =
          ((r * r) ^ (2 * d + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- The remaining multiplicities: the large eigenvalue has, on each side, an eigenvalue of
multiplicity at least three. Then some spectral projection is quadratic in the unit vector. -/
def H3 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧
        (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    4 ≤ σ.card → (∀ t ∈ σ, 1 ≤ m t) →
    (∃ α ∈ σ, 7 ≤ m α ∧ (∃ β ∈ σ, β < α ∧ 3 ≤ m β) ∧ ∃ γ ∈ σ, α < γ ∧ 3 ≤ m γ) →
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ,
      ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u

namespace KG
open Matrix Topology Filter

/-- Limits of values stay in the range of the limit matrix when the rank does not jump up. -/
lemma lim_range {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℝ) (y : ℝ → Fin n → ℝ)
    (hA : Continuous A) (hy : Continuous y)
    (hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (A t).rank ≤ (A 0).rank)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ x, (A t).mulVec x = y t) : ∃ x, (A 0).mulVec x = y 0 := by
  by_contra hno
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin ((A 0).rank + 1) → (Fin n → ℝ) :=
    fun t => Fin.cons (y t) (fun i => (A t).mulVec (c i))
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [f] using hy
    · simpa [f] using hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℝ (f 0) := by
    have hb : (fun i => (A 0).mulVec (c i)) = fun i => ((b i : _) : Fin n → ℝ) := by
      funext i
      exact hc i
    refine linearIndependent_finCons.2 ⟨?_, ?_⟩
    · rw [hb]
      exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    · intro hm
      have : Submodule.span ℝ (Set.range fun i => (A 0).mulVec (c i)) ≤
          LinearMap.range (A 0).mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨c i, rfl⟩
      obtain ⟨x, hx⟩ := this hm
      exact hno ⟨x, hx⟩
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℝ (f t) :=
    (hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, x, h3⟩ := (hev.and (hr.and hx)).exists
  have h4 : Submodule.span ℝ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨x, h3⟩
    · exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  rw [finrank_span_eq_card h1, Fintype.card_fin] at h5
  have : (A t).rank = Module.finrank ℝ (LinearMap.range (A t).mulVecLin) := rfl
  omega

/-- For a symmetric matrix the range is orthogonal to the kernel. -/
lemma sym_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) (x y : Fin n → ℝ) :
    A.mulVec x ⬝ᵥ y = x ⬝ᵥ A.mulVec y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

section Pencil
variable {n p : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ)

lemma pencil_expand (hs : ∀ u v, T u v = T v u) (X Y : Fin n → ℝ) (t : ℝ) :
    T (X + t • Y) (X + t • Y) = T X X + (2 * t) • T X Y + (t * t) • T Y Y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs Y X]
  module

lemma pencil_cont (hs : ∀ u v, T u v = T v u) (X Y : Fin n → ℝ) :
    Continuous fun t : ℝ => T (X + t • Y) (X + t • Y) := by
  simp only [pencil_expand T hs]
  fun_prop

lemma line_ne {X Y : Fin n → ℝ} (hX : X ≠ 0) : ∀ᶠ t in 𝓝 (0 : ℝ), X + t • Y ≠ 0 := by
  have : Continuous fun t : ℝ => X + t • Y := by fun_prop
  exact this.continuousAt.eventually_ne (by simpa using hX)

/-- First order: the derivative maps the kernel to the range. -/
lemma first_order (hs : ∀ u v, T u v = T v u) (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    {X : Fin n → ℝ} (hX : X ≠ 0) {w : Fin p → ℝ} (hw : (T X X).mulVec w = 0) (Y : Fin n → ℝ) :
    ∃ x, (T X X).mulVec x = (T X Y).mulVec w := by
  obtain ⟨x, hx⟩ := lim_range (fun t => T (X + t • Y) (X + t • Y))
    (fun t => (2 : ℝ) • (T X Y).mulVec w + t • (T Y Y).mulVec w) (pencil_cont T hs X Y)
    (by fun_prop) (by
      filter_upwards [(line_ne (Y := Y) hX).filter_mono nhdsWithin_le_nhds] with t ht
      rw [hr _ ht, zero_smul, add_zero, hr _ hX]) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      refine ⟨t⁻¹ • w, ?_⟩
      rw [pencil_expand T hs, add_mulVec, add_mulVec, mulVec_smul, hw, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_smul, smul_zero, zero_add, smul_smul, smul_smul]
      congr 2 <;> field_simp)
  refine ⟨(1 / 2 : ℝ) • x, ?_⟩
  simp only [zero_smul, add_zero] at hx
  rw [mulVec_smul, hx, smul_smul]
  norm_num

/-- Second order: the Schur complement of a pencil of constant rank vanishes on the kernel. -/
lemma second_order (hs : ∀ u v, T u v = T v u) (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    {X : Fin n → ℝ} (hX : X ≠ 0) {w z : Fin p → ℝ} (hw : (T X X).mulVec w = 0) (Y : Fin n → ℝ)
    (hz : (T X X).mulVec z = (2 : ℝ) • (T X Y).mulVec w) :
    ∃ x, (T X X).mulVec x = (T Y Y).mulVec w - (2 : ℝ) • (T X Y).mulVec z := by
  obtain ⟨x, hx⟩ := lim_range (fun t => T (X + t • Y) (X + t • Y))
    (fun t => (T Y Y).mulVec w - (2 : ℝ) • (T X Y).mulVec z - t • (T Y Y).mulVec z)
    (pencil_cont T hs X Y)
    (by fun_prop) (by
      filter_upwards [(line_ne (Y := Y) hX).filter_mono nhdsWithin_le_nhds] with t ht
      rw [hr _ ht, zero_smul, add_zero, hr _ hX]) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      refine ⟨(t⁻¹ * t⁻¹) • (w - t • z), ?_⟩
      rw [pencil_expand T hs, mulVec_smul, add_mulVec, add_mulVec]
      simp only [mulVec_sub, mulVec_smul, smul_mulVec, hw, hz]
      match_scalars <;> field_simp <;> ring)
  exact ⟨x, by simpa using hx⟩

end Pencil

lemma herm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.transpose = A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h]

lemma rank_smul' {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A).rank = A.rank := by
  have h1 : ∀ (B : Matrix (Fin n) (Fin p) ℝ) (d : ℝ), (d • B).rank ≤ B.rank := by
    intro B d
    have : d • B = (d • (1 : Matrix (Fin n) (Fin n) ℝ)) * B := by simp
    rw [this]
    exact Matrix.rank_mul_le_right _ _
  refine le_antisymm (h1 _ _) ?_
  have := h1 (c • A) c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- Orthonormal eigenvectors of a symmetric matrix. -/
lemma spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) :
    ∃ (x : Fin n → Fin n → ℝ) (e : Fin n → ℝ),
      (∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) ∧ (∀ i, A.mulVec (x i) = e i • x i) ∧
      (∀ v : Fin n → ℝ, v = ∑ i, (x i ⬝ᵥ v) • x i) ∧
      A.rank = Fintype.card {i // e i ≠ 0} := by
  have h := herm hA
  refine ⟨fun i => (h.eigenvectorBasis i).ofLp, h.eigenvalues, ?_, ?_, ?_,
    h.rank_eq_card_non_zero_eigs⟩
  · intro i j
    have := orthonormal_iff_ite.1 h.eigenvectorBasis.orthonormal i j
    rw [← this, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp
  · intro i
    exact h.mulVec_eigenvectorBasis i
  · intro v
    have := h.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)
    have h2 := congrArg (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) this
    rw [map_sum] at h2
    simp only [map_smul] at h2
    refine Eq.trans h2.symm ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [h.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simp

lemma skew_of {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (h : ∀ u, J.mulVec u ⬝ᵥ u = 0) :
    J.transpose = -J := by
  have hq : ∀ u v, J.mulVec u ⬝ᵥ v + J.mulVec v ⬝ᵥ u = 0 := by
    intro u v
    have := h (u + v)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h u, h v] at this
    linarith
  ext i j
  have := hq (Pi.single i 1) (Pi.single j 1)
  simp at this
  simp only [transpose_apply, Matrix.neg_apply]
  linarith

lemma normalize {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) :
    ∃ (r : ℝ) (v : Fin n → ℝ), r ≠ 0 ∧ v ⬝ᵥ v = 1 ∧ u = r • v := by
  have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    fun h => hu (dotProduct_self_eq_zero.1 h.symm)
  have hs : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine ⟨Real.sqrt (u ⬝ᵥ u), (Real.sqrt (u ⬝ᵥ u))⁻¹ • u, hs, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- Two symmetric matrices with the same quadratic form are equal. -/
lemma eq_of_quad {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) (h : ∀ y, A.mulVec y ⬝ᵥ y = B.mulVec y ⬝ᵥ y) : A = B := by
  have h1 : (A - B).transpose = -(A - B) := skew_of fun y => by
    rw [sub_mulVec, sub_dotProduct, h, sub_self]
  rw [transpose_sub, hA, hB] at h1
  have h2 : (2 : ℝ) • (A - B) = 0 := by
    rw [two_smul]
    nth_rw 1 [h1]
    simp
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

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

/-- Pair symmetry. -/
lemma pair_symm' {α : Type} {R : α → α → α → α → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : α) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 l i j k]

lemma sum4 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ k, ∑ j, ∑ i, ∑ l, f i j k l := by
  have h1 : ∀ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ k, ∑ j, ∑ i, f i j k l := by
    intro l
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)
      (f := fun i k => f i _ k l)]
    rw [Finset.sum_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- The polarized Jacobi operator. -/
lemma polar {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ, ∀ u v l i,
      T u v l i = ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l := by
  refine ⟨LinearMap.mk₂ ℝ (fun u v => Matrix.of fun l i =>
    ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l) ?_ ?_ ?_ ?_, fun _ _ _ _ => rfl⟩
  · intro a b c
    ext l i
    simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro r a c
    ext l i
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro a b c
    ext l i
    simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro r a c
    ext l i
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

section Curv
variable {n ν : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
  (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (hr : ∀ u, u ≠ 0 → (T u u).rank = ν)
include hs ht hp hr

/-- Duality for the kernel. -/
lemma dual {X v : Fin n → ℝ} (hX : X ≠ 0) (hv : (T X X).mulVec v = 0) :
    (T v v).mulVec X = 0 := by
  obtain ⟨x, hx⟩ := first_order T hs ν hr hX hv ((T v v).mulVec X)
  refine dotProduct_self_eq_zero.1 ?_
  rw [← hp X ((T v v).mulVec X) v v, ← hx, sym_dot (ht X X), hv, dotProduct_zero]

end Curv

/-- The polarized Jacobi operator with its symmetries. -/
lemma bil {n : ℕ} {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      (∀ u, T u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (∀ u v, T u v = T v u) ∧ (∀ u v, (T u v).transpose = T u v) ∧
      ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v := by
  have h4 := pair_symm' h1 h2 h3
  obtain ⟨T, hT⟩ := polar R
  have hTu : ∀ u, T u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := by
    intro u
    ext l i
    rw [hT, of_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hs : ∀ u v, T u v = T v u := by
    intro u v
    ext l i
    rw [hT, hT]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have ht : ∀ u v, (T u v).transpose = T u v := by
    intro u v
    ext l i
    rw [transpose_apply, hT, hT, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have : R l k j i = R i j k l := by rw [h4 l k j i, h1 j i l k, h2 i j l k, neg_neg]
    rw [this]
    ring
  have hdot : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = ∑ l, ∑ i, ∑ j, ∑ k,
      (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l * x i * y l := by
    intro u v x y
    simp only [mulVec, dotProduct, hT, Finset.sum_mul]
  have hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v := by
    intro u v x y
    have e : ∀ u v x y : Fin n → ℝ, (T u v).mulVec x ⬝ᵥ y = ∑ l, ∑ i, ∑ j, ∑ k,
        (1 / 2 : ℝ) * (u j * v k * x i * y l) * (R i j k l + R i k j l) := by
      intro u v x y
      rw [hdot]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      have : ∀ g : Fin n → Fin n → ℝ, ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * g j k *
          x i * y l = ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k * x i * y l) * (g j k + g k j) := by
        intro g
        have a1 : ∑ j, ∑ k, (1 / 2 : ℝ) * (v j * u k) * g j k * x i * y l =
            ∑ j, ∑ k, (1 / 2 : ℝ) * (v k * u j) * g k j * x i * y l := Finset.sum_comm
        have a2 : ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * g j k * x i * y l =
            ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k) * g j k * x i * y l +
              ∑ j, ∑ k, (1 / 2 : ℝ) * (v j * u k) * g j k * x i * y l := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [a2, a1]
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      exact this fun j k => R i j k l
    rw [e, e, sum4]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have a1 : R j i l k = R i j k l := by rw [h1 j i l k, h2 i j l k, neg_neg]
    have a2 : R j l i k = R i k j l := h4 j l i k
    rw [a1, a2]
    ring
  exact ⟨T, hTu, hs, ht, hp⟩

end KG

namespace KG.Cas

open Polynomial Finset

/-- Rational functions in several variables. -/
private abbrev MvRatFunc (σ R : Type) [CommRing R] : Type := FractionRing (MvPolynomial σ R)

/-- The element x is a sum of m squares. -/
private def IsSumSqOfLength {K : Type*} [Field K] (m : ℕ) (x : K) : Prop := ∃ f : Fin m → K, x = ∑ i, f i * f i

/-- Clear a common denominator for a finite tuple in `FractionRing R`. -/
lemma clear_denom {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (f : Fin m → FractionRing R) :
    ∃ (d : R) (p : Fin m → R), d ≠ 0 ∧
      ∀ i, algebraMap R (FractionRing R) d * f i = algebraMap R (FractionRing R) (p i) := by
  classical
  have hrep : ∀ i : Fin m, ∃ (n : R) (den : nonZeroDivisors R),
      algebraMap R (FractionRing R) (den : R) * f i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (f i)
    refine ⟨n, den, ?_⟩
    rw [← h]; dsimp only; rw [IsLocalization.mk'_spec' (FractionRing R) n den]
  choose num den hspec using hrep
  refine ⟨∏ j : Fin m, (den j : R),
    fun i => (∏ j ∈ univ.erase i, (den j : R)) * num i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
  · intro i
    have hprod : (∏ j : Fin m, (den j : R)) =
        (∏ j ∈ univ.erase i, (den j : R)) * (den i : R) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (den j : R)) (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_assoc, hspec i, ← map_mul]

/-- A univariate real polynomial vanishing everywhere is zero. -/
lemma real_poly_eq_zero_of_eval_eq_zero (p : ℝ[X]) (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hcard : (Finset.range (p.natDegree + 1)).card ≤ p.roots.toFinset.card := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℝ)) := Nat.cast_injective
    have hsub : (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ)) ⊆ p.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact h x
    calc (Finset.range (p.natDegree + 1)).card
        = ((Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
  simp only [Finset.card_range] at hcard
  omega

/-- A multivariate real polynomial vanishing everywhere is zero. -/
lemma mvPoly_eq_zero_of_eval_eq_zero :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), (∀ x : Fin k → ℝ, MvPolynomial.eval x p = 0) → p = 0
  | 0, p, h => by
    have h0 : MvPolynomial.eval (fun i : Fin 0 => i.elim0) p = 0 := h _
    have hp : p = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 => i.elim0) p) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb
        exact (hb (Finsupp.ext fun i => i.elim0)).elim
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [hp, h0, map_zero]
  | k + 1, p, h => by
    let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
    have hq : q = 0 := by
      apply Polynomial.ext
      intro d
      simp only [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_eq_zero (q.coeff d)
      intro x
      have hmap : q.map (MvPolynomial.eval x) = 0 := by
        apply real_poly_eq_zero_of_eval_eq_zero
        intro t
        have hev : (q.map (MvPolynomial.eval x)).eval t = MvPolynomial.eval (Fin.cons t x) p := by
          exact (MvPolynomial.eval_eq_eval_mv_eval' x t p).symm
        rw [hev]
        exact h (Fin.cons t x)
      have hc := congr_arg (fun r : ℝ[X] => r.coeff d) hmap
      simpa [Polynomial.coeff_map] using hc
    exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using hq)

/-- Sums of squares in `MvPolynomial (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvPoly (k : ℕ) {m : ℕ} (p : Fin m → MvPolynomial (Fin k) ℝ)
    (h : ∑ i, p i ^ 2 = 0) : ∀ i, p i = 0 := by
  intro i
  apply mvPoly_eq_zero_of_eval_eq_zero
  intro x
  have hx : ∑ j : Fin m, (MvPolynomial.eval x (p j)) ^ 2 = 0 := by
    have := congr_arg (MvPolynomial.eval x) h
    simpa [map_sum, map_pow] using this
  have hsq : (MvPolynomial.eval x (p i)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hx i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

/-- Sums of squares in `MvRatFunc (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvRatFunc (k : ℕ) {m : ℕ} (f : Fin m → MvRatFunc (Fin k) ℝ)
    (h : ∑ i, f i ^ 2 = 0) : ∀ i, f i = 0 := by
  obtain ⟨d, p, hd, hspec⟩ := clear_denom f
  have hsum : ∑ i, p i ^ 2 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ)
    rw [map_sum, map_zero]
    have hrewrite :
        ∑ i, algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (p i ^ 2) =
        algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ^ 2 * ∑ i, f i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_pow]
    rw [hrewrite, h, mul_zero]
  have hp0 := anisotropic_mvPoly k p hsum
  intro i
  have hd_ne : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ≠ 0 := by
    intro h0
    apply hd
    exact IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (by simpa using h0)
  have hmul : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d * f i = 0 := by
    rw [hspec i, hp0 i, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hd_ne

/-- Over an anisotropic field `K`, the `2 * D`-th coefficient of a sum of squares of polynomials
with `natDegree ≤ D` is the sum of squares of their `D`-th coefficients. -/
lemma coeff_two_mul_sq_of_natDegree_le {K : Type*} [Field K] {r : K[X]} {D : ℕ}
    (hr : r.natDegree ≤ D) : (r ^ 2).coeff (2 * D) = (r.coeff D) ^ 2 := by
  rw [sq, sq, Polynomial.coeff_mul, Finset.sum_eq_single (D, D)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : D < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h1), zero_mul]
    · have h2 : D < x.2 := by
        by_contra h2'
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h2), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega

/-- Over an anisotropic field, a nontrivial sum of squares of polynomials is nonzero and has
`natDegree = 2 * max_i (p i).natDegree`. -/
lemma sum_sq_ne_zero_and_natDegree {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (p : Fin m → K[X]) (hne : ∃ i, p i ≠ 0) :
    let D := Finset.univ.sup (fun i => (p i).natDegree)
    (∑ i, p i ^ 2) ≠ 0 ∧ (∑ i, p i ^ 2).natDegree = 2 * D := by
  intro D
  have hle_D : ∀ i, (p i).natDegree ≤ D := fun i => Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
  have hcoeff : (∑ i, p i ^ 2).coeff (2 * D) = ∑ i, ((p i).coeff D) ^ 2 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => coeff_two_mul_sq_of_natDegree_le (hle_D i)
  have hcoeff_ne : (∑ i, p i ^ 2).coeff (2 * D) ≠ 0 := by
    rw [hcoeff]
    intro hzero
    have hall := haniso (fun i => (p i).coeff D) hzero
    obtain ⟨i₀, hi₀⟩ := hne
    by_cases hD : D = 0
    · have hd0 : (p i₀).natDegree = 0 := Nat.eq_zero_of_le_zero (hD ▸ hle_D i₀)
      have hlc : (p i₀).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi₀
      rw [Polynomial.leadingCoeff, hd0, ← hD] at hlc
      exact hlc (hall i₀)
    · have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (fun i => (p i).natDegree)
      have hj_ne : p j ≠ 0 := by
        intro hpj
        rw [hpj, Polynomial.natDegree_zero] at hj
        exact hD hj
      have hlc : (p j).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hj_ne
      rw [Polynomial.leadingCoeff, ← hj] at hlc
      exact hlc (hall j)
  have hsum_ne : (∑ i, p i ^ 2) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  refine ⟨hsum_ne, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)⟩
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  calc (p i ^ 2).natDegree ≤ 2 * (p i).natDegree := Polynomial.natDegree_pow_le
    _ ≤ 2 * D := Nat.mul_le_mul_left 2 (hle_D i)

/-- Cassels' Lemma (1964): over an anisotropic field `K`, if `f ∈ K[X]` satisfies
`f * q^2 = ∑ p_i^2` with `q ≠ 0`, then `f = ∑ r_i^2` in `K[X]`. -/
lemma cassels_lemma {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (f : K[X]) :
    ∀ (d : ℕ) (q : K[X]) (p : Fin m → K[X]),
      q ≠ 0 → q.natDegree ≤ d → f * q ^ 2 = ∑ i, p i ^ 2 →
      ∃ r : Fin m → K[X], f = ∑ i, r i ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro q p hq hqd hfq
    by_cases hdeg0 : q.natDegree = 0
    · set c₀ : K := q.coeff 0
      have hqC : q = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : c₀ ≠ 0 := by
        intro hc
        apply hq
        rw [hqC, hc, map_zero]
      refine ⟨fun i => Polynomial.C c₀⁻¹ * p i, ?_⟩
      have h1 : ∑ i, (Polynomial.C c₀⁻¹ * p i) ^ 2 =
          Polynomial.C (c₀⁻¹ ^ 2) * ∑ i, p i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, map_pow]
      rw [h1, ← hfq, hqC, ← map_pow, mul_left_comm, ← map_mul]
      have hinv : c₀⁻¹ ^ 2 * c₀ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
      rw [hinv, map_one, mul_one]
    · have hqpos : 0 < q.natDegree := Nat.pos_of_ne_zero hdeg0
      let g : Fin m → K[X] := fun i => p i / q
      let r : Fin m → K[X] := fun i => p i % q
      have hdiv : ∀ i, p i = q * g i + r i := fun i => (EuclideanDomain.div_add_mod (p i) q).symm
      by_cases hall0 : ∀ i, r i = 0
      · refine ⟨g, ?_⟩
        have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
        apply mul_right_cancel₀ hq2
        rw [hfq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiv i, hall0 i, add_zero, mul_comm q (g i), mul_pow]
      · push Not at hall0
        have hr_deg : ∀ i, (r i).natDegree < q.natDegree := by
          intro i
          by_cases hri : r i = 0
          · rw [hri, Polynomial.natDegree_zero]
            exact hqpos
          · have hlt := Polynomial.degree_mod_lt (p i) hq
            rwa [Polynomial.degree_eq_natDegree hri, Polynomial.degree_eq_natDegree hq,
              Nat.cast_lt] at hlt
        obtain ⟨hS_ne, hS_deg⟩ := sum_sq_ne_zero_and_natDegree haniso r hall0
        let D := Finset.univ.sup (fun i => (r i).natDegree)
        have hD_lt : D < q.natDegree := by
          obtain ⟨i₀, _⟩ := hall0
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
            (fun i => (r i).natDegree)
          rw [show D = (r j).natDegree from hj]; exact hr_deg j
        -- Cassels reflection
        let A : K[X] := (∑ i, g i ^ 2) - f
        let B : K[X] := (∑ i, p i * g i) - f * q
        let q₁ : K[X] := q * A - 2 * B
        let p₁ : Fin m → K[X] := fun i => A * p i - 2 * B * g i
        have hS_eq : ∑ i, r i ^ 2 = q * q₁ := by
          have hr_sub : ∀ i, r i = p i - q * g i := fun i => by
            have := hdiv i
            linear_combination -this
          have hexp : ∑ i, r i ^ 2 =
              (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, r i ^ 2
                = ∑ i, (p i ^ 2 - 2 * q * (p i * g i) + q ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hr_sub i]; ring
              _ = (∑ i, p i ^ 2) - ∑ i, 2 * q * (p i * g i) + ∑ i, q ^ 2 * g i ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          simp only [q₁, A, B]
          ring
        have hq₁_ne : q₁ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hS_eq
          exact hS_ne hS_eq
        have hq₁_deg : q₁.natDegree < q.natDegree := by
          have hmul_deg : (q * q₁).natDegree = q.natDegree + q₁.natDegree :=
            Polynomial.natDegree_mul hq hq₁_ne
          rw [← hS_eq, hS_deg] at hmul_deg
          omega
        have hfq₁ : f * q₁ ^ 2 = ∑ i, p₁ i ^ 2 := by
          have hexp : ∑ i, p₁ i ^ 2 =
              A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                4 * B ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, p₁ i ^ 2
                = ∑ i, (A ^ 2 * p i ^ 2 - 4 * A * B * (p i * g i) + 4 * B ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [p₁]; ring
              _ = (∑ i, A ^ 2 * p i ^ 2) - (∑ i, 4 * A * B * (p i * g i)) +
                    (∑ i, 4 * B ^ 2 * g i ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                    4 * B ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          have hpg : ∑ i, p i * g i = B + f * q := by simp only [B]; ring
          have hgg : ∑ i, g i ^ 2 = A + f := by simp only [A]; ring
          rw [hpg, hgg]
          simp only [q₁]
          ring
        exact ih q₁.natDegree (lt_of_lt_of_le hq₁_deg hqd) q₁ p₁ hq₁_ne le_rfl hfq₁

/-- Variable-adjunction step: if `c` is not a sum of `m` squares in an anisotropic field `K`
of characteristic zero, then `C c + X^2` is not a sum of `m + 1` squares in `K[X]`. -/
lemma not_sum_sq_poly_add_X_sq {K : Type*} [Field K] [CharZero K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} {c : K} (hc : ¬ IsSumSqOfLength m c) :
    ¬ ∃ p : Fin (m + 1) → K[X], Polynomial.C c + Polynomial.X ^ 2 = ∑ i, p i ^ 2 := by
  rintro ⟨p, hp⟩
  have hne : ∃ i, p i ≠ 0 := by
    by_contra h0
    push Not at h0
    have hsum0 : (∑ i, p i ^ 2) = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i]; ring
    rw [hsum0] at hp
    have hcoeff2 := congr_arg (fun r : K[X] => r.coeff 2) hp
    simp [Polynomial.coeff_X_pow] at hcoeff2
  obtain ⟨_, hdeg⟩ := sum_sq_ne_zero_and_natDegree haniso p hne
  have hdeg_lhs : (Polynomial.C c + Polynomial.X ^ 2 : K[X]).natDegree = 2 := by
    have hCdeg : (Polynomial.C c : K[X]).natDegree < (Polynomial.X ^ 2 : K[X]).natDegree := by
      simp [Polynomial.natDegree_C]
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hCdeg,
      Polynomial.natDegree_X_pow]
  rw [← hp, hdeg_lhs] at hdeg
  have hdeg_le : ∀ i, (p i).natDegree ≤ 1 := fun i => by
    have hi : (p i).natDegree ≤ Finset.univ.sup (fun j => (p j).natDegree) :=
      Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
    omega
  have hp0_lin : p 0 = Polynomial.C ((p 0).coeff 1) * Polynomial.X +
      Polynomial.C ((p 0).coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg_le 0; omega)]
      simp
  set a : K := (p 0).coeff 1
  set b : K := (p 0).coeff 0
  have heval0 : ∃ t : K, ((p 0).eval t) ^ 2 = t ^ 2 := by
    by_cases ha : a = 1
    · refine ⟨-b / 2, ?_⟩
      rw [hp0_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C, ha]
      have h2 : (2 : K) ≠ 0 := by norm_num
      field_simp [h2]
      ring
    · refine ⟨b / (1 - a), ?_⟩
      rw [hp0_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C]
      have h1a : (1 - a : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
      field_simp [h1a]
      ring
  obtain ⟨t, ht⟩ := heval0
  have hev : c + t ^ 2 = ((p 0).eval t) ^ 2 + ∑ i : Fin m, ((p i.succ).eval t) ^ 2 := by
    have := congr_arg (Polynomial.eval t) hp
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum] at this
    rw [Fin.sum_univ_succ] at this
    exact this
  rw [ht] at hev
  apply hc
  refine ⟨fun i => (p i.succ).eval t, ?_⟩
  have hcancel : c = ∑ i : Fin m, ((p i.succ).eval t) ^ 2 := by
    linear_combination hev
  simpa [sq] using hcancel

/-- The sum of the squares of k + 1 variables is not a sum of k squares of rational functions. -/
theorem cassels :
    ∀ n : ℕ, ¬ IsSumSqOfLength n (algebraMap (MvPolynomial (Fin (n + 1)) ℝ) (MvRatFunc (Fin (n + 1)) ℝ)
      (∑ i, MvPolynomial.X i * MvPolynomial.X i))
  | 0 => by
    rintro ⟨f, hf⟩
    rw [Fin.sum_univ_zero, Fin.sum_univ_one] at hf
    have h := IsFractionRing.injective (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ)
      (hf.trans (map_zero _).symm)
    exact MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin 1) (mul_self_eq_zero.1 h)
  | k + 1 => by
    intro hsum
    have ih := cassels k
    set K := MvRatFunc (Fin (k + 1)) ℝ
    set ιK : MvPolynomial (Fin (k + 1)) ℝ →+* K :=
      algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)
    set ιKX : K[X] →+* FractionRing K[X] := algebraMap K[X] (FractionRing K[X])
    -- Build the injective ring homomorphism MvPolynomial (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X]
    let e := MvPolynomial.finSuccEquiv ℝ (k + 1)
    let φPoly : MvPolynomial (Fin (k + 1 + 1)) ℝ →+* K[X] :=
      (Polynomial.mapRingHom ιK).comp e.toAlgHom.toRingHom
    have hφPoly_inj : Function.Injective φPoly := by
      have hιK_inj : Function.Injective ιK :=
        IsFractionRing.injective (MvPolynomial (Fin (k + 1)) ℝ) K
      exact (Polynomial.map_injective ιK hιK_inj).comp e.injective
    let φ : MvPolynomial (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X] := ιKX.comp φPoly
    have hφ_inj : Function.Injective φ :=
      (IsFractionRing.injective K[X] (FractionRing K[X])).comp hφPoly_inj
    let Φ : MvRatFunc (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X] :=
      IsFractionRing.lift hφ_inj
    -- Compute the image of 1 + ∑ i : Fin (k + 1), X i * X i under φPoly
    set c : K := ιK (∑ i : Fin (k + 1), MvPolynomial.X i * MvPolynomial.X i)
    have himg : φPoly (∑ i : Fin (k + 1 + 1), MvPolynomial.X i * MvPolynomial.X i) =
        Polynomial.C c + Polynomial.X ^ 2 := by
      have hX0 : φPoly (MvPolynomial.X 0) = Polynomial.X := by
        simp [φPoly, e, MvPolynomial.finSuccEquiv_X_zero]
      have hXs : ∀ i : Fin (k + 1), φPoly (MvPolynomial.X i.succ) = Polynomial.C (ιK (MvPolynomial.X i)) := by
        intro i
        simp [φPoly, e, MvPolynomial.finSuccEquiv_X_succ]
      rw [Fin.sum_univ_succ, map_add, map_mul, hX0, map_sum]
      have hsum_eq : ∑ i : Fin (k + 1), φPoly (MvPolynomial.X i.succ * MvPolynomial.X i.succ) =
          Polynomial.C (ιK (∑ i : Fin (k + 1), MvPolynomial.X i * MvPolynomial.X i)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hXs i, ← map_mul, ← map_mul]
      rw [hsum_eq]
      simp only [c]
      ring
    obtain ⟨g, hg⟩ := hsum
    have hΦg : ιKX (Polynomial.C c + Polynomial.X ^ 2) = ∑ i : Fin (k + 1), (Φ (g i)) ^ 2 := by
      have := congr_arg Φ hg
      rw [IsFractionRing.lift_algebraMap] at this
      rw [show φ = ιKX.comp φPoly from rfl, RingHom.comp_apply, himg] at this
      simp only [map_sum, map_mul] at this
      simpa [sq] using this
    obtain ⟨q, p, hq, hspec⟩ := clear_denom (fun i => Φ (g i))
    have hpoly_eq : (Polynomial.C c + Polynomial.X ^ 2) * q ^ 2 = ∑ i : Fin (k + 1), p i ^ 2 := by
      apply IsFractionRing.injective K[X] (FractionRing K[X])
      rw [map_mul, map_pow, map_sum, hΦg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_comm, mul_pow]
    have hpoly_sum := cassels_lemma (anisotropic_mvRatFunc (k + 1))
      (Polynomial.C c + Polynomial.X ^ 2) q.natDegree q p hq le_rfl hpoly_eq
    exact not_sum_sq_poly_add_X_sq (anisotropic_mvRatFunc (k + 1)) ih hpoly_sum

end KG.Cas

namespace KG
open Matrix

/-- Rational functions in fifteen variables. -/
private abbrev KK : Type := Cas.MvRatFunc (Fin 15) ℝ

/-- The squared norm in fifteen variables. -/
private noncomputable def dS : MvPolynomial (Fin 15) ℝ := ∑ i, MvPolynomial.X i * MvPolynomial.X i

private noncomputable def dK : KK := algebraMap (MvPolynomial (Fin 15) ℝ) KK dS

lemma no_seven (f : Fin 7 → KK) : dK ≠ ∑ i, f i * f i := by
  intro h
  refine Cas.cassels 14 ⟨fun i => if h : i.1 < 7 then f ⟨i.1, h⟩ else 0, ?_⟩
  refine h.trans ?_
  simp [Fin.sum_univ_succ]

/-- The eight square identity. -/
lemma euler (a b : Fin 8 → KK) : ∃ c : Fin 7 → KK,
    (∑ i, a i * a i) * (∑ i, b i * b i) = (∑ i, a i * b i) * (∑ i, a i * b i) + ∑ i, c i * c i := by
  refine ⟨![a 0 * b 1 - a 1 * b 0 - a 2 * b 3 + a 3 * b 2 - a 4 * b 5 + a 5 * b 4 + a 6 * b 7 - a 7 * b 6,
    a 0 * b 2 + a 1 * b 3 - a 2 * b 0 - a 3 * b 1 - a 4 * b 6 - a 5 * b 7 + a 6 * b 4 + a 7 * b 5,
    a 0 * b 3 - a 1 * b 2 + a 2 * b 1 - a 3 * b 0 - a 4 * b 7 + a 5 * b 6 - a 6 * b 5 + a 7 * b 4,
    a 0 * b 4 + a 1 * b 5 + a 2 * b 6 + a 3 * b 7 - a 4 * b 0 - a 5 * b 1 - a 6 * b 2 - a 7 * b 3,
    a 0 * b 5 - a 1 * b 4 + a 2 * b 7 - a 3 * b 6 + a 4 * b 1 - a 5 * b 0 + a 6 * b 3 - a 7 * b 2,
    a 0 * b 6 - a 1 * b 7 - a 2 * b 4 + a 3 * b 5 + a 4 * b 2 - a 5 * b 3 - a 6 * b 0 + a 7 * b 1,
    a 0 * b 7 + a 1 * b 6 - a 2 * b 5 - a 3 * b 4 + a 4 * b 3 + a 5 * b 2 - a 6 * b 1 - a 7 * b 0], ?_⟩
  simp [Fin.sum_univ_succ]
  ring

lemma aniso {m : ℕ} (f : Fin m → KK) (h : ∑ i, f i * f i = 0) : ∀ i, f i = 0 :=
  Cas.anisotropic_mvRatFunc 15 f (by simpa only [sq] using h)

lemma eight (a b : Fin 8 → KK) (h1 : ∑ i, a i * a i = dK * ∑ i, b i * b i)
    (h2 : ∑ i, a i * b i = 0) : (∀ i, a i = 0) ∧ ∀ i, b i = 0 := by
  by_cases hs : ∑ i, b i * b i = 0
  · rw [hs, mul_zero] at h1
    exact ⟨aniso a h1, aniso b hs⟩
  exfalso
  obtain ⟨c, hc⟩ := euler a b
  rw [h1, h2] at hc
  refine no_seven (fun i => c i / ∑ i, b i * b i) ?_
  have : ∑ i, c i / (∑ i, b i * b i) * (c i / ∑ i, b i * b i) =
      (∑ i, c i * c i) / ((∑ i, b i * b i) * ∑ i, b i * b i) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [div_mul_div_comm]
  rw [this, eq_div_iff (mul_ne_zero hs hs)]
  linear_combination hc

/-- Functions on the null cone: the variable ω is a square root of minus the squared norm. -/
private abbrev EE : Type := QuadraticAlgebra KK (-dK) 0

lemma re_sum {m : ℕ} (f : Fin m → EE) : (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum (AddMonoidHom.mk' (fun x : EE => x.re) fun _ _ => rfl) f Finset.univ

lemma im_sum {m : ℕ} (f : Fin m → EE) : (∑ i, f i).im = ∑ i, (f i).im :=
  map_sum (AddMonoidHom.mk' (fun x : EE => x.im) fun _ _ => rfl) f Finset.univ

lemma sq8 (x : Fin 8 → EE) (h : ∑ i, x i * x i = 0) : ∀ i, x i = 0 := by
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  rw [re_sum] at h1
  rw [im_sum] at h2
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero, zero_mul, add_zero] at h1 h2
  obtain ⟨h3, h4⟩ := eight (fun i => (x i).re) (fun i => (x i).im) (by
    rw [Finset.sum_add_distrib] at h1
    have e : ∑ i, -dK * (x i).im * (x i).im = -(dK * ∑ i, (x i).im * (x i).im) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at h1
    linear_combination h1) (by
    have e : ∑ i, ((x i).re * (x i).im + (x i).im * (x i).re) = 2 * ∑ i, (x i).re * (x i).im := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at h2
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero)
  exact fun i => QuadraticAlgebra.ext (h3 i) (h4 i)

/-- At most eight squares of functions on the null cone sum to zero only if each one is zero. -/
lemma sqm {m : ℕ} (hm : m ≤ 8) (x : Fin m → EE) (h : ∑ i, x i * x i = 0) : ∀ i, x i = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  have h1 := sq8 (fun i => Fin.append x (fun _ : Fin k => (0 : EE)) (Fin.cast hk i)) (by
    have e := Equiv.sum_comp (finCongr hk) (fun i => Fin.append x (fun _ : Fin k => (0 : EE)) i *
      Fin.append x (fun _ : Fin k => (0 : EE)) i)
    refine e.trans ?_
    rw [Fin.sum_univ_add]
    simpa using h)
  intro i
  have := h1 (Fin.cast hk.symm (Fin.castAdd k i))
  simpa using this

lemma nil {m : ℕ} (hm : m ≤ 8) {S : Matrix (Fin m) (Fin m) EE} (hS : S.transpose = S)
    (h : S * S = 0) : S = 0 := by
  ext1 i j
  refine sqm hm (fun j => S i j) ?_ j
  have := congrFun (congrFun h i) i
  rw [Matrix.mul_apply] at this
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
  rw [show S j i = S i j from congrFun (congrFun hS i) j]

/-- A nilpotent matrix of the form W W^T with at most eight columns has square zero. -/
lemma core {n m : ℕ} (hm : m ≤ 8) {A : Matrix (Fin n) (Fin n) EE} {W : Matrix (Fin n) (Fin m) EE}
    {u : EE} (hu : IsUnit u) (hA : u • A = W * W.transpose) (h3 : A * (A * A) = 0) : A * A = 0 := by
  have e3 : W * W.transpose * (W * W.transpose * (W * W.transpose)) = 0 := by
    rw [← hA]
    simp only [Matrix.smul_mul, Matrix.mul_smul, h3, smul_zero]
  have hs : (W.transpose * W).transpose = W.transpose * W := by
    rw [transpose_mul, transpose_transpose]
  have h4 : (W.transpose * W * (W.transpose * W)) * (W.transpose * W * (W.transpose * W)) = 0 := by
    have : (W.transpose * W * (W.transpose * W)) * (W.transpose * W * (W.transpose * W)) =
        W.transpose * (W * W.transpose * (W * W.transpose * (W * W.transpose))) * W := by
      simp only [Matrix.mul_assoc]
    rw [this, e3, Matrix.mul_zero, Matrix.zero_mul]
  have h5 := nil hm hs (nil hm (by rw [transpose_mul, hs]) h4)
  have h6 : (u * u) • (A * A) = 0 := by
    have : (u * u) • (A * A) = (u • A) * (u • A) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [this, hA, Matrix.mul_assoc, ← Matrix.mul_assoc W.transpose, h5, Matrix.zero_mul,
      Matrix.mul_zero]
  have h7 := (hu.mul hu).unit.isUnit
  calc A * A = (↑(hu.mul hu).unit⁻¹ : EE) • ((u * u) • (A * A)) := by
        rw [smul_smul, IsUnit.val_inv_mul, one_smul]
    _ = 0 := by rw [h6, smul_zero]

end KG

namespace KG
open Matrix

/-- Coefficients of the fifteen last variables. -/
private noncomputable def ιE : MvPolynomial (Fin 15) ℝ →ₐ[ℝ] EE :=
  (IsScalarTower.toAlgHom ℝ KK EE).comp (IsScalarTower.toAlgHom ℝ (MvPolynomial (Fin 15) ℝ) KK)

/-- Restriction of a polynomial in sixteen variables to the null cone. -/
private noncomputable def φE : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] EE :=
  MvPolynomial.aeval (Fin.cons QuadraticAlgebra.omega fun j => ιE (MvPolynomial.X j))

lemma ιE_apply (p : MvPolynomial (Fin 15) ℝ) :
    ιE p = ⟨algebraMap (MvPolynomial (Fin 15) ℝ) KK p, 0⟩ := rfl

lemma φE_rename (p : MvPolynomial (Fin 15) ℝ) : φE (MvPolynomial.rename Fin.succ p) = ιE p := by
  have : φE.comp (MvPolynomial.rename Fin.succ) = ιE := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [φE]
  exact DFunLike.congr_fun this p

/-- The squared norm in sixteen variables. -/
private noncomputable def q16 : MvPolynomial (Fin 16) ℝ := ∑ i, MvPolynomial.X i * MvPolynomial.X i

lemma q16_eq : q16 = MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.rename Fin.succ dS := by
  rw [q16, Fin.sum_univ_succ, dS, map_sum]
  simp

lemma φE_q16 : φE q16 = 0 := by
  rw [q16_eq, map_add, φE_rename, map_mul, ιE_apply]
  have : φE (MvPolynomial.X 0) = QuadraticAlgebra.omega := by simp [φE]
  rw [this]
  rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
  exact QuadraticAlgebra.ext (neg_add_cancel _) (add_zero _)

/-- A polynomial that vanishes on the null cone is divisible by the squared norm. -/
lemma φE_ker (p : MvPolynomial (Fin 16) ℝ) (h : φE p = 0) : ∃ c, p = q16 * c := by
  let e := MvPolynomial.finSuccEquiv ℝ 15
  let g : Polynomial (MvPolynomial (Fin 15) ℝ) := Polynomial.X ^ 2 + Polynomial.C dS
  have hg : g.Monic := Polynomial.monic_X_pow_add_C _ two_ne_zero
  have hq : e q16 = g := by
    rw [q16_eq, map_add]
    have h1 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have h2 : e (MvPolynomial.rename Fin.succ dS) = Polynomial.C dS := by
      simp [e, MvPolynomial.finSuccEquiv_rename_finSuccEquiv, dS, MvPolynomial.finSuccEquiv_X_succ]
    rw [map_mul, h1, h2, ← sq]
  let ψ : Polynomial (MvPolynomial (Fin 15) ℝ) →+* EE :=
    Polynomial.eval₂RingHom ιE.toRingHom QuadraticAlgebra.omega
  have hψ : ∀ r, ψ (e r) = φE r := by
    intro r
    have : ψ.comp e.toAlgHom.toRingHom = φE.toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · have h1 : e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := e.commutes r
        change ψ (e (MvPolynomial.C r)) = φE (MvPolynomial.C r)
        rw [h1]
        exact (Polynomial.eval₂_C _ _).trans ((ιE.commutes r).trans (φE.commutes r).symm)
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [ψ, e, φE, MvPolynomial.finSuccEquiv_X_zero]
        · simp [ψ, e, φE, MvPolynomial.finSuccEquiv_X_succ]
    exact DFunLike.congr_fun this r
  have hd := Polynomial.modByMonic_add_div (e p) g
  obtain ⟨r, hr⟩ : ∃ r, r = e p %ₘ g := ⟨_, rfl⟩
  rw [← hr] at hd
  have hdeg : r.natDegree < 2 := by
    rw [hr]
    have := Polynomial.natDegree_modByMonic_lt (e p) hg (by
      intro h1
      have := congrArg Polynomial.natDegree h1
      simp [g] at this)
    simpa [g] using this
  have hr0 : ψ r = 0 := by
    have h1 := congrArg ψ hd
    rw [map_add, map_mul, hψ, h, ← hq, hψ, φE_q16, zero_mul, add_zero] at h1
    exact h1
  have hr1 : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    conv_lhs => rw [Polynomial.as_sum_range' r 2 hdeg]
    simp [Finset.sum_range_succ, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hr2 : ψ r = ⟨algebraMap (MvPolynomial (Fin 15) ℝ) KK (r.coeff 0),
      algebraMap (MvPolynomial (Fin 15) ℝ) KK (r.coeff 1)⟩ := by
    conv_lhs => rw [hr1]
    have : ∀ s, ψ (Polynomial.C s) = ιE s := fun s => Polynomial.eval₂_C _ _
    rw [map_add, map_mul, this, this, ιE_apply, ιE_apply]
    have : ψ Polynomial.X = QuadraticAlgebra.omega := Polynomial.eval₂_X _ _
    rw [this]
    ext <;> simp
  rw [hr0] at hr2
  have inj := IsFractionRing.injective (MvPolynomial (Fin 15) ℝ) KK
  have k0 : r.coeff 0 = 0 := inj ((congrArg QuadraticAlgebra.re hr2).symm.trans (map_zero _).symm)
  have k1 : r.coeff 1 = 0 := inj ((congrArg QuadraticAlgebra.im hr2).symm.trans (map_zero _).symm)
  rw [k0, k1, map_zero, zero_mul, add_zero] at hr1
  refine ⟨e.symm (e p /ₘ g), e.injective ?_⟩
  rw [map_mul, hq, AlgEquiv.apply_symm_apply]
  rw [hr1, zero_add] at hd
  exact hd.symm

/-- A homogeneous polynomial of degree two is a quadratic form. -/
lemma deg_two (p : MvPolynomial (Fin 16) ℝ) (hp : p.IsHomogeneous 2) :
    ∃ B : Fin 16 → Fin 16 → ℝ, ∀ u, MvPolynomial.eval u p = ∑ j, ∑ k, u j * u k * B j k := by
  have h : ∀ d ∈ p.support, ∃ j k, d = Finsupp.single j 1 + Finsupp.single k 1 := by
    intro d hd
    have h1 := hp (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply] at h1
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
    have h1' : d.degree = 2 := h1
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at h1'
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hd0
    have e1 : Finsupp.single j 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj)
    obtain ⟨c, rfl⟩ := exists_add_of_le e1
    rw [map_add, Finsupp.degree_single] at h1'
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at h1'
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hc0
    have e2 : Finsupp.single k 1 ≤ c := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
    obtain ⟨c', rfl⟩ := exists_add_of_le e2
    rw [map_add, Finsupp.degree_single] at h1'
    have : c' = 0 := (Finsupp.degree_eq_zero_iff c').1 (by omega)
    exact ⟨j, k, by rw [this, add_zero]⟩
  choose! f g hfg using h
  refine ⟨fun j k => ∑ d ∈ p.support, if j = f d ∧ k = g d then p.coeff d else 0, fun u => ?_⟩
  rw [MvPolynomial.eval_eq']
  simp only [Finset.mul_sum]
  conv_rhs =>
    enter [2, j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_eq_single (f d), Finset.sum_eq_single (g d)]
  · rw [if_pos ⟨rfl, rfl⟩, mul_comm]
    congr 1
    conv_lhs => rw [hfg d hd]
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, Finsupp.single_apply, pow_ite,
      pow_one, pow_zero, Finset.prod_ite_eq, Finset.mem_univ, if_true]
  · intro k _ hk
    rw [if_neg fun h => hk h.2, mul_zero]
  · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ => by rw [if_neg fun h => hj h.1, mul_zero]
  · simp

lemma hom_eval {n : ℕ} {p : MvPolynomial (Fin 16) ℝ} (hp : p.IsHomogeneous n) (r : ℝ)
    (u : Fin 16 → ℝ) : MvPolynomial.eval (r • u) p = r ^ n * MvPolynomial.eval u p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 := hp (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h1
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show ∑ i ∈ d.support, d i = n from h1]
  ring

/-- Exact division of a quartic form by the squared norm gives a quadratic form. -/
lemma quartic (p c : MvPolynomial (Fin 16) ℝ) (h : p = q16 * c)
    (h4 : ∀ (r : ℝ) u, MvPolynomial.eval (r • u) p = r ^ 4 * MvPolynomial.eval u p) :
    ∃ B : Fin 16 → Fin 16 → ℝ, ∀ u,
      MvPolynomial.eval u p = (u ⬝ᵥ u) * ∑ j, ∑ k, u j * u k * B j k := by
  have hq : ∀ u : Fin 16 → ℝ, MvPolynomial.eval u q16 = u ⬝ᵥ u := by
    intro u
    simp [q16, dotProduct]
  obtain ⟨B, hB⟩ := deg_two (MvPolynomial.homogeneousComponent 2 c)
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 c)
  refine ⟨B, fun u => ?_⟩
  rw [h, map_mul, hq, ← hB]
  by_cases hu : u ⬝ᵥ u = 0
  · rw [hu, zero_mul, zero_mul]
  congr 1
  have hc : ∀ r : ℝ, r ≠ 0 → MvPolynomial.eval (r • u) c = r ^ 2 * MvPolynomial.eval u c := by
    intro r hr
    have h1 := h4 r u
    rw [h, map_mul, map_mul, hq, hq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hr hr) hu) ?_
    linear_combination h1
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (c.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval u (MvPolynomial.homogeneousComponent i c)) * Polynomial.X ^ i
  have hP : P = Polynomial.C (MvPolynomial.eval u c) * Polynomial.X ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : ℝ)).infinite_compl.mono fun r hr => ?_)
    have hr0 : r ≠ 0 := hr
    show P.eval r = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm, ← hc r hr0]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent c]
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    exact (hom_eval (MvPolynomial.homogeneousComponent_isHomogeneous i c) r u).symm
  have h2 := congrArg (fun Q : Polynomial ℝ => Q.coeff 2) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    if_true, mul_one] at h2
  rw [← h2]
  by_cases hd : 2 ∈ Finset.range (c.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem 2 hd]
    · simp
    · intro i _ hi
      rw [if_neg (Ne.symm hi), mul_zero]
  · rw [Finset.sum_eq_zero, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    · simpa using hd
    · intro i hi
      rw [if_neg, mul_zero]
      rintro rfl
      exact hd hi

end KG

namespace KG
open Matrix Topology

section Reg
variable (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ)

variable (G : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)

/-- Directions in the span of the given vectors, with one coordinate equal to one. -/
private def dir {m : ℕ} (c : Fin (m + 1) → Fin 16 → ℝ) (i : Fin (m + 1)) (x : Fin m → ℝ) : Fin 16 → ℝ :=
  c i + ∑ j, x j • c (i.succAbove j)

private def par {m k : ℕ} (c : Fin (m + 1) → Fin 16 → ℝ) (i : Fin (m + 1)) (J : Fin k → Fin 16)
    (z : (Fin m → ℝ) × (Fin k → ℝ)) : Fin 16 → ℝ :=
  fun a => ∑ r, z.2 r * G (dir c i z.1) a (J r)

lemma par_smooth {m k : ℕ} (hGs : ∀ F : (Fin m → ℝ) × (Fin k → ℝ) → Fin 16 → ℝ, ContDiff ℝ 1 F → ∀ a b, ContDiff ℝ 1 fun z => G (F z) a b) (c : Fin (m + 1) → Fin 16 → ℝ) (i : Fin (m + 1))
    (J : Fin k → Fin 16) : ContDiff ℝ 1 (par G c i J) := by
  have hD : ContDiff ℝ 1 fun z : (Fin m → ℝ) × (Fin k → ℝ) => dir c i z.1 := by
    rw [contDiff_pi]
    intro a
    simp only [dir, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  rw [contDiff_pi]
  intro a
  simp only [par]
  exact ContDiff.sum fun r _ => ContDiff.mul (by fun_prop) (hGs _ hD _ _)

variable (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)

include hs ht hp in
/-- There is a point whose Jacobi kernel meets the span of the given kernel vectors only in zero. -/
theorem regular {m k : ℕ} (hmk : m + k = 15) (hr : ∀ u, u ≠ 0 → (T u u).rank = m + 1)
    (hGs : ∀ F : (Fin m → ℝ) × (Fin k → ℝ) → Fin 16 → ℝ, ContDiff ℝ 1 F → ∀ a b, ContDiff ℝ 1 fun z => G (F z) a b)
    (hG0 : ∀ w, T w w * G w = 0)
    (hGu : ∀ w u, w ≠ 0 → (T w w).mulVec u = 0 → ∃ c : ℝ, c ≠ 0 ∧ (G w).mulVec u = c • u)
    {c : Fin (m + 1) → Fin 16 → ℝ} (hc : LinearIndependent ℝ c) :
    ∃ u, ∀ a : Fin (m + 1) → ℝ, a ≠ 0 → (T u u).mulVec (∑ i, a i • c i) ≠ 0 := by
  by_contra hno
  push Not at hno
  have hsub : (Set.univ : Set (Fin 16 → ℝ)) ⊆
      ⋃ q : Fin (m + 1) × (Fin k → Fin 16), Set.range (par G c q.1 q.2) := by
    intro u _
    obtain ⟨a, ha, hu⟩ := hno u
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    have hi' : a i ≠ 0 := hi
    obtain ⟨x, hx⟩ : ∃ x : Fin m → ℝ, x = fun j => (a i)⁻¹ * a (i.succAbove j) := ⟨_, rfl⟩
    have hdir : dir c i x = (a i)⁻¹ • ∑ j, a j • c j := by
      rw [Fin.sum_univ_succAbove _ i, smul_add, smul_smul, inv_mul_cancel₀ hi', one_smul, dir, hx,
        Finset.smul_sum]
      simp only [smul_smul]
    obtain ⟨w, hw⟩ : ∃ w, w = dir c i x := ⟨_, rfl⟩
    have hw0 : w ≠ 0 := by
      rw [hw, hdir]
      refine smul_ne_zero (inv_ne_zero hi') fun h0 => ha ?_
      exact funext (Fintype.linearIndependent_iff.1 hc a h0)
    have hww : w ⬝ᵥ w ≠ 0 := fun h => hw0 (dotProduct_self_eq_zero.1 h)
    by_cases hu0 : u = 0
    · refine Set.mem_iUnion.2 ⟨(i, fun _ => 0), (0, 0), ?_⟩
      rw [hu0]
      funext a
      simp [par]
    have huw : (T w w).mulVec u = 0 := by
      refine dual T hs ht hp hr hu0 ?_
      rw [hw, hdir, mulVec_smul, hu, smul_zero]
    obtain ⟨c1, hc1, hgu⟩ := hGu w u hw0 huw
    have hg0 := hG0 w
    have hle : Submodule.span ℝ (Set.range (G w).col) ≤ LinearMap.ker (T w w).mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show (T w w).mulVec ((G w).col j) = 0
      funext a
      exact congrFun (congrFun hg0 a) j
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (G w).col)) ≤ k := by
      refine (Submodule.finrank_mono hle).trans ?_
      have h1 := LinearMap.finrank_range_add_finrank_ker (T w w).mulVecLin
      have h2 : Module.finrank ℝ (LinearMap.range (T w w).mulVecLin) = m + 1 := hr w hw0
      rw [h2, Module.finrank_fin_fun] at h1
      omega
    obtain ⟨f, hf1, hf2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
      (Set.range (G w).col)
    choose J hJ using hf1
    have hmem : u ∈ Submodule.span ℝ (Set.range f) := by
      rw [hf2]
      have h1 : (G w).mulVec u ∈ Submodule.span ℝ (Set.range (G w).col) := by
        rw [← Matrix.range_mulVecLin]
        exact ⟨u, rfl⟩
      rw [hgu] at h1
      exact (Submodule.smul_mem_iff _ hc1).1 h1
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    obtain ⟨n, hn⟩ : ∃ n, n = Module.finrank ℝ (Submodule.span ℝ (Set.range (G w).col)) :=
      ⟨_, rfl⟩
    refine Set.mem_iUnion.2 ⟨(i, fun r => if h : r.1 < Module.finrank ℝ
      (Submodule.span ℝ (Set.range (G w).col)) then J ⟨r.1, h⟩ else 0),
      (x, fun r => if h : r.1 < Module.finrank ℝ
      (Submodule.span ℝ (Set.range (G w).col)) then z ⟨r.1, h⟩ else 0), ?_⟩
    funext a
    rw [← hz, Finset.sum_apply]
    simp only [par, ← hw]
    symm
    refine Finset.sum_of_injOn (fun r => Fin.castLE hfin r) (fun _ _ _ _ h => Fin.castLE_injective _ h)
      (by simp) ?_ ?_
    · intro r _ hr'
      rw [dif_neg, zero_mul]
      intro h
      exact hr' ⟨⟨r.1, h⟩, by simp, by ext; rfl⟩
    · intro r _
      have h1 : (Fin.castLE hfin r).1 < Module.finrank ℝ
        (Submodule.span ℝ (Set.range (G w).col)) := r.2
      rw [dif_pos h1, dif_pos h1]
      show z r * f r a = z r * G w a (J r)
      rw [← hJ r]
      rfl
  have h1 : dimH (Set.univ : Set (Fin 16 → ℝ)) ≤ 15 := by
    refine (dimH_mono hsub).trans ?_
    rw [dimH_iUnion]
    refine iSup_le fun q => (par_smooth G (hGs := fun F hF a b => hGs F hF a b) c q.1 q.2).dimH_range_le.trans ?_
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
    rw [hmk]
    norm_num
  rw [Real.dimH_univ_eq_finrank, Module.finrank_fin_fun] at h1
  norm_num at h1

end Reg
end KG

namespace KG
open Matrix Topology

/-- The product of the factors A - a r over a list. -/
private def gl {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K) (r : K) : List K → Matrix (Fin n) (Fin n) K
  | [] => 1
  | a :: L => (A - (a * r) • 1) * gl A r L

lemma gl_ker {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (hr : r ≠ 0) {u : Fin n → ℝ} (hu : A.mulVec u = 0) :
    ∀ L : List ℝ, (∀ a ∈ L, a ≠ 0) → ∃ c : ℝ, c ≠ 0 ∧ (gl A r L).mulVec u = c • u
  | [], _ => ⟨1, one_ne_zero, by simp [gl]⟩
  | a :: L, h => by
    obtain ⟨c, hc, he⟩ := gl_ker A r hr hu L fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨-(a * r) * c, mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (h a List.mem_cons_self) hr)) hc, ?_⟩
    rw [gl, ← mulVec_mulVec, he, mulVec_smul, sub_mulVec, hu, smul_mulVec, one_mulVec]
    module

lemma gl_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} (A : X → Matrix (Fin n) (Fin n) ℝ) (r : X → ℝ)
    (hA : ∀ a b, ContDiff ℝ 1 fun x => A x a b) (hr : ContDiff ℝ 1 r) :
    ∀ (L : List ℝ) (a b : Fin n), ContDiff ℝ 1 fun x => gl (A x) (r x) L a b
  | [], a, b => by simp only [gl]; exact contDiff_const
  | c :: L, a, b => by
    simp only [gl, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact ContDiff.sum fun l _ => ((hA _ _).sub ((contDiff_const.mul hr).mul contDiff_const)).mul (gl_smooth A r hA hr L l b)

/-- Orthogonal projections indexed by a finite set. -/
private structure Pr (τ : Finset ℝ) (E : ℝ → Matrix (Fin 16) (Fin 16) ℝ) : Prop where
  s : ∀ t ∈ τ, (E t).transpose = E t
  i : ∀ t ∈ τ, E t * E t = E t
  o : ∀ s ∈ τ, ∀ t ∈ τ, s ≠ t → E s * E t = 0

namespace Pr
variable {τ : Finset ℝ} {E : ℝ → Matrix (Fin 16) (Fin 16) ℝ} (h : Pr τ E)
include h

lemma mulL (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ τ) : E t * (∑ s ∈ τ, f s • E s) = f t • E t := by
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem t ht]
  · rw [Matrix.mul_smul, h.i t ht]
  · intro s hs hst
    rw [Matrix.mul_smul, h.o t ht s hs hst.symm, smul_zero]

lemma mulR (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ τ) : (∑ s ∈ τ, f s • E s) * E t = f t • E t := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem t ht]
  · rw [Matrix.smul_mul, h.i t ht]
  · intro s hs hst
    rw [Matrix.smul_mul, h.o s hs t ht hst, smul_zero]

lemma mul (f g : ℝ → ℝ) : (∑ s ∈ τ, f s • E s) * (∑ s ∈ τ, g s • E s) = ∑ s ∈ τ, (f s * g s) • E s := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Matrix.smul_mul, h.mulL g hs, smul_smul]

lemma tr (f : ℝ → ℝ) : (∑ s ∈ τ, f s • E s).transpose = ∑ s ∈ τ, f s • E s := by
  rw [transpose_sum]
  exact Finset.sum_congr rfl fun s hs => by rw [transpose_smul, h.s s hs]

lemma gl_mul (f g : ℝ → ℝ) (r : ℝ) (L : List ℝ) : (∑ s ∈ τ, g s • E s) * gl (∑ s ∈ τ, f s • E s) r L =
    ∑ s ∈ τ, (g s * (L.map fun a => f s - a * r).prod) • E s := by
  induction L generalizing g with
  | nil => simp [gl]
  | cons a L ih =>
    rw [gl, ← Matrix.mul_assoc, Matrix.mul_sub, h.mul, Matrix.mul_smul, Matrix.mul_one]
    have : ∑ s ∈ τ, (g s * f s) • E s - (a * r) • ∑ s ∈ τ, g s • E s = ∑ s ∈ τ, (g s * (f s - a * r)) • E s := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by module
    rw [this, ih]
    exact Finset.sum_congr rfl fun s _ => by rw [List.map_cons, List.prod_cons, mul_assoc]

lemma gl_kill (f g : ℝ → ℝ) (L : List ℝ) (hL : ∀ s ∈ τ, f s ∈ L) :
    (∑ s ∈ τ, g s • E s) * gl (∑ s ∈ τ, f s • E s) 1 L = 0 := by
  rw [h.gl_mul]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [List.prod_eq_zero (List.mem_map.2 ⟨f s, hL s hs, by ring⟩), mul_zero, zero_smul]

lemma posd (f : ℝ → ℝ) (hf : ∀ s ∈ τ, 0 ≤ f s) (v : Fin 16 → ℝ) : 0 ≤ (∑ s ∈ τ, f s • E s).mulVec v ⬝ᵥ v := by
  rw [sum_mulVec, sum_dotProduct]
  refine Finset.sum_nonneg fun s hs => ?_
  rw [smul_mulVec, smul_dotProduct, smul_eq_mul]
  refine mul_nonneg (hf s hs) ?_
  have e : (E s).mulVec v ⬝ᵥ v = (E s).mulVec v ⬝ᵥ (E s).mulVec v := by
    rw [sym_dot (h.s s hs), sym_dot (h.s s hs), mulVec_mulVec, h.i s hs]
  rw [e]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma rank (f : ℝ → ℝ) (hf : ∀ s ∈ τ, f s ≠ 0) : ((∑ s ∈ τ, f s • E s).rank : ℝ) = ∑ s ∈ τ, (E s).trace := by
  have a1 : (∑ s ∈ τ, (1 : ℝ) • E s) * (∑ s ∈ τ, (1 : ℝ) • E s) = ∑ s ∈ τ, (1 : ℝ) • E s := by
    rw [h.mul]; simp
  have a2 := rank_proj (h.tr fun _ => 1) a1
  have a3 : (∑ s ∈ τ, f s • E s).rank = (∑ s ∈ τ, (1 : ℝ) • E s).rank := by
    refine le_antisymm ?_ ?_
    · have : ∑ s ∈ τ, f s • E s = (∑ s ∈ τ, f s • E s) * ∑ s ∈ τ, (1 : ℝ) • E s := by rw [h.mul]; simp
      rw [this]; exact Matrix.rank_mul_le_right _ _
    · have : ∑ s ∈ τ, (1 : ℝ) • E s = (∑ s ∈ τ, f s • E s) * ∑ s ∈ τ, (f s)⁻¹ • E s := by
        rw [h.mul]; exact Finset.sum_congr rfl fun s hs => by rw [mul_inv_cancel₀ (hf s hs)]
      rw [this]; exact Matrix.rank_mul_le_left _ _
  rw [a3, a2, trace_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [one_smul]
end Pr
end KG

namespace KG
open Matrix Topology

/-- A square root with as many rows as the rank, applied to the range. -/
lemma half {ν : ℕ} {A : Matrix (Fin 16) (Fin 16) ℝ} (hA : A.transpose = A) (hr : A.rank = ν)
    (hpos : ∀ v, 0 ≤ A.mulVec v ⬝ᵥ v) :
    ∃ C : Matrix (Fin ν) (Fin 16) ℝ, ∀ z,
      C.mulVec (A.mulVec z) ⬝ᵥ C.mulVec (A.mulVec z) = A.mulVec z ⬝ᵥ z := by
  obtain ⟨x, e, h1, h2, h3, h4⟩ := spec hA
  rw [hr] at h4
  let σ : Fin ν ≃ {i // e i ≠ 0} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, h4])
  have he : ∀ i, 0 ≤ e i := by
    intro i
    have := hpos (x i)
    rw [h2, smul_dotProduct, h1, if_pos rfl, smul_eq_mul, mul_one] at this
    exact this
  have hc : ∀ i z, x i ⬝ᵥ A.mulVec z = e i * (x i ⬝ᵥ z) := by
    intro i z
    rw [← sym_dot hA, h2, smul_dotProduct, smul_eq_mul]
  refine ⟨Matrix.of fun s a => (Real.sqrt (e (σ s)))⁻¹ * x (σ s) a, fun z => ?_⟩
  have e1 : ∀ s, (Matrix.of fun (s : Fin ν) a => (Real.sqrt (e (σ s)))⁻¹ * x (σ s) a).mulVec
      (A.mulVec z) s = (Real.sqrt (e (σ s)))⁻¹ * (e (σ s) * (x (σ s) ⬝ᵥ z)) := by
    intro s
    rw [← hc]
    simp only [mulVec, dotProduct, of_apply, Finset.mul_sum, mul_assoc]
  have e2 : A.mulVec z ⬝ᵥ z = ∑ i, e i * (x i ⬝ᵥ z) * (x i ⬝ᵥ z) := by
    conv_lhs => rw [h3 (A.mulVec z)]
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul, hc]
  have e3 : ∑ i, e i * (x i ⬝ᵥ z) * (x i ⬝ᵥ z) =
      ∑ s, e (σ s) * (x (σ s) ⬝ᵥ z) * (x (σ s) ⬝ᵥ z) := by
    rw [Equiv.sum_comp σ (fun i : {i // e i ≠ 0} => e i * (x i ⬝ᵥ z) * (x i ⬝ᵥ z))]
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => e i ≠ 0) (by simp)
      (fun i => e i * (x i ⬝ᵥ z) * (x i ⬝ᵥ z)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : e i = 0
    · simp [h0]
    · simp [h0]
  rw [e2, e3, dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [e1]
  have h5 : e (σ s) ≠ 0 := (σ s).2
  have h6 := Real.mul_self_sqrt (he (σ s))
  have h7 : Real.sqrt (e (σ s)) ≠ 0 := fun h => h5 (by rw [← h6, h, mul_zero])
  field_simp
  rw [sq (Real.sqrt _), h6]


/-- A compression with invertible value recovers a symmetric matrix of the same rank. -/
lemma compressD {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix (Fin 16) (Fin 16) ℝ} (hS : S.transpose = S) (hr : S.rank = Fintype.card ι)
    {Z : Matrix (Fin 16) ι ℝ} {D : Matrix ι ι ℝ} (hD : D * D = 1) {ρ : ℝ} (hρ : ρ ≠ 0) (h : Z.transpose * S * Z = ρ • D) :
    ρ • S = S * Z * D * (S * Z).transpose := by
  have h1 : LinearMap.range (S * Z).mulVecLin ≤ LinearMap.range S.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Z.mulVec v, by simp [mulVec_mulVec]⟩
  have h2 : Fintype.card ι ≤ (S * Z).rank := by
    have h3 : (1 : Matrix ι ι ℝ).rank = Fintype.card ι := Matrix.rank_one
    have h4 : (1 : Matrix ι ι ℝ) = (ρ⁻¹ • (D * Z.transpose)) * (S * Z) := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Z.transpose, h, Matrix.mul_smul, hD, smul_smul, inv_mul_cancel₀ hρ, one_smul]
    calc Fintype.card ι = (1 : Matrix ι ι ℝ).rank := h3.symm
      _ = ((ρ⁻¹ • (D * Z.transpose)) * (S * Z)).rank := by rw [← h4]
      _ ≤ (S * Z).rank := Matrix.rank_mul_le_right _ _
  have h3 := Submodule.eq_of_le_of_finrank_le h1 (by
    show S.rank ≤ (S * Z).rank
    rw [hr]
    exact h2)
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨c, hc⟩ : ∃ c, (S * Z).mulVec c = S.mulVec v := by
    have : S.mulVec v ∈ LinearMap.range (S * Z).mulVecLin := by
      rw [h3]
      exact ⟨v, rfl⟩
    exact this
  have e : (Z.transpose * S).mulVec v = ρ • D.mulVec c := by
    rw [← mulVec_mulVec, ← hc, mulVec_mulVec, ← Matrix.mul_assoc, h, smul_mulVec]
  rw [toLin'_apply, toLin'_apply, transpose_mul, hS, smul_mulVec, ← mulVec_mulVec v (S * Z * D), e,
    mulVec_smul, ← mulVec_mulVec, mulVec_mulVec _ D, hD, one_mulVec, hc]

section Main
variable (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ)

/-- The polynomial Jacobi matrix. -/
private noncomputable def pA : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ) :=
  Matrix.of fun l i => ∑ j, ∑ k, MvPolynomial.C (T (Pi.single j 1) (Pi.single k 1) l i) *
    (MvPolynomial.X j * MvPolynomial.X k)

lemma vec_sum (u : Fin 16 → ℝ) : u = ∑ j, u j • (Pi.single j 1 : Fin 16 → ℝ) := by
  funext a
  simp [Finset.sum_apply, Pi.single_apply]

lemma pA_eval (u : Fin 16 → ℝ) : (pA T).map (MvPolynomial.eval u) = T u u := by
  ext l i
  conv_rhs => rw [vec_sum u]
  simp only [pA, map_apply, of_apply, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring


variable (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (G : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)

include hs ht hp in
/-- A family of constant rank is congruent, over the rational functions, to a constant diagonal form. -/
theorem factorD {m k : ℕ} (hmk : m + k = 15) (hm : m + 1 ≤ 8) (hr : ∀ u, u ≠ 0 → (T u u).rank = m + 1)
    (hGs : ∀ F : (Fin m → ℝ) × (Fin k → ℝ) → Fin 16 → ℝ, ContDiff ℝ 1 F → ∀ a b, ContDiff ℝ 1 fun z => G (F z) a b)
    (hG0 : ∀ w, T w w * G w = 0)
    (hGu : ∀ w u, w ≠ 0 → (T w w).mulVec u = 0 → ∃ c : ℝ, c ≠ 0 ∧ (G w).mulVec u = c • u)
    {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = m + 1) {X : Fin 16 → ℝ} (hX : X ≠ 0)
    (C : Matrix ι (Fin 16) ℝ) (ε : ι → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (hC : ∀ z, ∑ s, ε s * (C.mulVec ((T X X).mulVec z) s * C.mulVec ((T X X).mulVec z) s) = (T X X).mulVec z ⬝ᵥ z) :
    ∃ (δ : MvPolynomial (Fin 16) ℝ) (N : Matrix (Fin 16) ι (MvPolynomial (Fin 16) ℝ)), δ ≠ 0 ∧
      (δ * δ) • pA T = N * (diagonal (fun i => MvPolynomial.C (ε i)) : Matrix ι ι (MvPolynomial (Fin 16) ℝ)) * N.transpose := by
  have hDD : diagonal ε * diagonal ε = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact hε i
  have hker : m + 1 ≤ Module.finrank ℝ (LinearMap.ker (T X X).mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (T X X).mulVecLin
    have h2 : Module.finrank ℝ (LinearMap.range (T X X).mulVecLin) = m + 1 := hr X hX
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨c0, hc0⟩ := exists_linearIndependent_of_le_finrank hker
  let c : Fin (m + 1) → Fin 16 → ℝ := fun i => (c0 i).1
  have hc : LinearIndependent ℝ c := hc0.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hcX : ∀ i, (T X X).mulVec (c i) = 0 := fun i => (c0 i).2
  let σ : Fin (m + 1) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hι])
  let W : Matrix (Fin 16) ι ℝ := Matrix.of fun a i => c (σ.symm i) a
  have hW : ∀ a : ι → ℝ, W.mulVec a = ∑ i, a (σ i) • c i := by
    intro a
    funext b
    simp only [W, mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ => by rw [σ.symm_apply_apply, mul_comm]
  have hWX : ∀ a, (T X X).mulVec (W.mulVec a) = 0 := by
    intro a
    rw [hW, mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mulVec_smul, hcX, smul_zero]
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin 16 → ℝ) → Matrix ι ι ℝ,
      Q = fun u => C * ((2 : ℝ) • T X u) * W := ⟨_, rfl⟩
  have hQa : ∀ u a, (Q u).mulVec a = C.mulVec ((2 : ℝ) • (T X u).mulVec (W.mulVec a)) := by
    intro u a
    rw [hQ]
    simp only [← mulVec_mulVec, smul_mulVec]
  have hquad : ∀ u a, ∑ s, ε s * ((Q u).mulVec a s * (Q u).mulVec a s) =
      (T u u).mulVec (W.mulVec a) ⬝ᵥ W.mulVec a := by
    intro u a
    obtain ⟨x, hx⟩ := first_order T hs _ hr hX (hWX a) u
    have hx2 : (T X X).mulVec ((2 : ℝ) • x) = (2 : ℝ) • (T X u).mulVec (W.mulVec a) := by
      rw [mulVec_smul, hx]
    obtain ⟨y, hy⟩ := second_order T hs _ hr hX (hWX a) u hx2
    have h1 := congrArg (fun z => z ⬝ᵥ W.mulVec a) hy
    simp only [sub_dotProduct, smul_dotProduct] at h1
    rw [sym_dot (ht X X), hWX, dotProduct_zero, sym_dot (ht X u), ← dotProduct_smul, ← hx2] at h1
    rw [hQa, ← hx2, hC, dotProduct_comm]
    linarith
  have e0 : ∀ {r : Type} [Fintype r] (M : Matrix r ι ℝ) (y : r → ℝ) (a : ι → ℝ),
      M.transpose.mulVec y ⬝ᵥ a = y ⬝ᵥ M.mulVec a := by
    intro r _ M y a
    rw [mulVec_transpose, dotProduct_mulVec]
  have hgram : ∀ u, (Q u).transpose * diagonal ε * Q u = W.transpose * T u u * W := by
    intro u
    have key : ∀ a : ι → ℝ, ((Q u).transpose * diagonal ε * Q u).mulVec a ⬝ᵥ a = (W.transpose * T u u * W).mulVec a ⬝ᵥ a := by
      intro a
      rw [Matrix.mul_assoc, ← mulVec_mulVec, e0, ← mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, e0, ← mulVec_mulVec, ← hquad]
      simp only [dotProduct, mulVec_diagonal, mul_assoc]
    have s1 : ((Q u).transpose * diagonal ε * Q u).transpose = (Q u).transpose * diagonal ε * Q u := by
      rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    have s2 : (W.transpose * T u u * W).transpose = W.transpose * T u u * W := by
      rw [transpose_mul, transpose_mul, transpose_transpose, ht, Matrix.mul_assoc]
    ext i j
    have p : ∀ M : Matrix ι ι ℝ, M.transpose = M → M i j = (1 / 2) * (M.mulVec (Pi.single i 1 + Pi.single j 1) ⬝ᵥ (Pi.single i 1 + Pi.single j 1) -
        M.mulVec (Pi.single i 1) ⬝ᵥ Pi.single i 1 - M.mulVec (Pi.single j 1) ⬝ᵥ Pi.single j 1) := by
      intro M hM
      have : M j i = M i j := congrFun (congrFun hM i) j
      have g : ∀ x y, M.mulVec (Pi.single x 1) ⬝ᵥ Pi.single y 1 = M y x := fun x y => by simp
      simp only [mulVec_add, add_dotProduct, dotProduct_add, g]
      linear_combination (-1 / 2 : ℝ) * this
    rw [p _ s1, p _ s2, key, key, key]
  have hfac : ∀ u, (Q u).det ≠ 0 → ((Q u).det * (Q u).det) • T u u =
      T u u * (W * (Q u).adjugate) * diagonal ε * (T u u * (W * (Q u).adjugate)).transpose := by
    intro u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      refine hu ?_
      have q0 : Q 0 = 0 := by
        rw [hQ]
        simp
      haveI ne : Nonempty ι := ⟨σ 0⟩
      rw [q0, Matrix.det_zero]
    refine compressD (ht u u) (by rw [hr u hu0, hι]) hDD (mul_ne_zero hu hu) ?_
    have e1 : (W * (Q u).adjugate).transpose * T u u * (W * (Q u).adjugate) =
        (Q u).adjugate.transpose * (W.transpose * T u u * W) * (Q u).adjugate := by
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    have e2 : (Q u).adjugate.transpose * ((Q u).transpose * diagonal ε * Q u) * (Q u).adjugate =
        (Q u * (Q u).adjugate).transpose * diagonal ε * (Q u * (Q u).adjugate) := by
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, ← hgram, e2, mul_adjugate, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul]
  obtain ⟨u0, hu0⟩ := regular T G hs ht hp hmk hr hGs hG0 hGu hc
  have hWi : ∀ a : ι → ℝ, a ≠ 0 → (T u0 u0).mulVec (W.mulVec a) ≠ 0 := fun a ha => by
    rw [hW]
    exact hu0 (fun i => a (σ i)) fun h => ha (funext fun j => by simpa using congrFun h (σ.symm j))
  have hdet0 : (Q u0).det ≠ 0 := by
    intro h0
    obtain ⟨a, ha, hQ0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hWi a ha ?_
    have hu00 : u0 ≠ 0 := by
      rintro rfl
      exact hWi a ha (by simp)
    -- the range of the operator is the image of the span
    have r1 : LinearMap.range (T u0 u0 * W).mulVecLin ≤ LinearMap.range (T u0 u0).mulVecLin := by
      rintro _ ⟨v, rfl⟩
      exact ⟨W.mulVec v, by simp [mulVec_mulVec]⟩
    have r2 : Module.finrank ℝ (LinearMap.range (T u0 u0 * W).mulVecLin) = m + 1 := by
      rw [LinearMap.finrank_range_of_inj, Module.finrank_fintype_fun_eq_card, hι]
      refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
      by_contra hb0
      exact hWi b hb0 (by simpa [mulVec_mulVec] using hb)
    have r3 := Submodule.eq_of_le_of_finrank_le r1 (by
      rw [r2]; exact (hr u0 hu00).le)
    refine dotProduct_eq_zero _ fun z => ?_
    obtain ⟨b, hb⟩ : ∃ b, (T u0 u0 * W).mulVec b = (T u0 u0).mulVec z := by
      have : (T u0 u0).mulVec z ∈ LinearMap.range (T u0 u0 * W).mulVecLin := by rw [r3]; exact ⟨z, rfl⟩
      exact this
    rw [sym_dot (ht u0 u0), ← hb, ← mulVec_mulVec, ← sym_dot (ht u0 u0), ← e0, mulVec_mulVec, mulVec_mulVec,
      ← hgram, ← mulVec_mulVec, hQ0, mulVec_zero, zero_dotProduct]
  -- polynomial versions
  let P16 : Matrix ι ι (MvPolynomial (Fin 16) ℝ) := Matrix.of fun a b =>
    ∑ j : Fin 16, MvPolynomial.C (Q (Pi.single j 1) a b) * MvPolynomial.X j
  have hP16 : ∀ u, P16.map (MvPolynomial.eval u) = Q u := by
    intro u
    have hlin : Q u = ∑ j, u j • Q (Pi.single j 1) := by
      conv_lhs => rw [vec_sum u]
      simp only [hQ, map_sum, map_smul, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm (2 : ℝ), Matrix.mul_smul, Matrix.smul_mul]
    rw [hlin]
    ext a b
    simp [P16, Matrix.sum_apply, mul_comm]
  let W16 : Matrix (Fin 16) ι (MvPolynomial (Fin 16) ℝ) :=
    Matrix.of fun a b => MvPolynomial.C (W a b)
  let K16 : Matrix (Fin 16) ι (MvPolynomial (Fin 16) ℝ) := W16 * P16.adjugate
  let N : Matrix (Fin 16) ι (MvPolynomial (Fin 16) ℝ) := pA T * K16
  have hN : ∀ u, N.map (MvPolynomial.eval u) = T u u * (W * (Q u).adjugate) := by
    intro u
    have e1 : (P16.adjugate).map (MvPolynomial.eval u) = (Q u).adjugate := by
      rw [← hP16 u]
      exact (MvPolynomial.eval u).map_adjugate P16
    have e2 : W16.map (MvPolynomial.eval u) = W := by
      ext a b
      simp [W16]
    have e3 : K16.map (MvPolynomial.eval u) = W * (Q u).adjugate := by
      rw [Matrix.map_mul, e1, e2]
    rw [Matrix.map_mul, e3, pA_eval]
  have hdet : ∀ u, MvPolynomial.eval u P16.det = (Q u).det := by
    intro u
    rw [← hP16 u]
    exact (MvPolynomial.eval u).map_det P16
  have hdet1 : P16.det ≠ 0 := by
    intro h
    refine hdet0 ?_
    rw [← hdet, h, map_zero]
  refine ⟨P16.det, N, hdet1, ?_⟩
  ext1 a b
  refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : P16.det * (((P16.det * P16.det) • pA T) a b -
    (N * (diagonal (fun i => MvPolynomial.C (ε i)) : Matrix ι ι (MvPolynomial (Fin 16) ℝ)) * N.transpose) a b) = 0)).resolve_left hdet1)
  refine MvPolynomial.funext fun u => ?_
  rw [map_mul, map_zero, hdet]
  by_cases h0 : (Q u).det = 0
  · rw [h0, zero_mul]
  refine mul_eq_zero_of_right _ ?_
  have e1 := congrFun (congrFun (hfac u h0) a) b
  have e2 : (N * (diagonal (fun i => MvPolynomial.C (ε i)) : Matrix ι ι (MvPolynomial (Fin 16) ℝ)) * N.transpose).map (MvPolynomial.eval u) =
      T u u * (W * (Q u).adjugate) * diagonal ε * (T u u * (W * (Q u).adjugate)).transpose := by
    rw [Matrix.map_mul, Matrix.map_mul, show N.transpose.map (MvPolynomial.eval u) =
      (N.map (MvPolynomial.eval u)).transpose from rfl, hN, diagonal_map (map_zero _)]
    simp only [MvPolynomial.eval_C]
  have e3 := congrFun (congrFun (pA_eval T u) a) b
  have e4 := congrFun (congrFun e2 a) b
  rw [map_apply] at e3 e4
  rw [map_sub, e4, ← e1, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
    map_mul, hdet, e3, sub_self]
end Main
end KG

namespace KG
open Matrix

private abbrev PP := MvPolynomial (Fin 16) ℝ

lemma smap {a b : Type} {K L : Type*} [CommRing K] [CommRing L] (ψ : K →+* L) (x : K) (M : Matrix a b K) :
    (x • M).map ψ = ψ x • M.map ψ := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

/-- Nonzero functions on the null cone are units. -/
lemma unitE {z : EE} (hz : z ≠ 0) : IsUnit z := by
  have h1 : z.re * z.re + dK * (z.im * z.im) ≠ 0 := by
    intro h
    have e : dK = ∑ i : Fin 15, algebraMap (MvPolynomial (Fin 15) ℝ) KK (MvPolynomial.X i) * algebraMap (MvPolynomial (Fin 15) ℝ) KK (MvPolynomial.X i) := by
      rw [dK, dS, map_sum]; simp only [map_mul]
    have := aniso (Fin.cons z.re fun i : Fin 15 => algebraMap (MvPolynomial (Fin 15) ℝ) KK (MvPolynomial.X i) * z.im) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h' : z.re * z.re + (∑ i : Fin 15, algebraMap (MvPolynomial (Fin 15) ℝ) KK (MvPolynomial.X i) * algebraMap (MvPolynomial (Fin 15) ℝ) KK (MvPolynomial.X i)) * (z.im * z.im) = 0 :=
        (congrArg (fun q => z.re * z.re + q * (z.im * z.im)) e).symm.trans h
      refine Eq.trans ?_ h'
      rw [Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring)
    have r0 : z.re = 0 := this 0
    have i0 : z.im = 0 := by
      have := this (Fin.succ 0)
      simp only [Fin.cons_succ] at this
      refine (mul_eq_zero.1 this).resolve_left fun h => ?_
      exact MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin 15) (IsFractionRing.injective (MvPolynomial (Fin 15) ℝ) KK (h.trans (map_zero _).symm))
    exact hz (QuadraticAlgebra.ext r0 i0)
  let w : EE := ⟨z.re, -z.im⟩
  have e : z * w = algebraMap KK EE (z.re * z.re + dK * (z.im * z.im)) := by
    refine QuadraticAlgebra.ext ?_ ?_
    · simp [w, QuadraticAlgebra.re_mul]; ring
    · simp [w, QuadraticAlgebra.im_mul]; ring
  have := (IsUnit.mk0 _ h1).map (algebraMap KK EE)
  rw [← e] at this
  exact isUnit_of_mul_isUnit_left this

lemma q16_ne : q16 ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (Pi.single 0 1 : Fin 16 → ℝ)) h
  simp [q16, Pi.single_apply] at this

lemma φmul {x y : PP} (h : φE (x * y) = 0) (hx : φE x ≠ 0) : φE y = 0 := by
  rw [map_mul] at h
  exact (unitE hx).mul_right_eq_zero.1 h

lemma φpow {x : PP} (hx : φE x ≠ 0) (n : ℕ) : φE (x ^ n) ≠ 0 := by
  rw [map_pow]
  intro h
  have : IsUnit (0 : EE) := h ▸ (unitE hx).pow n
  exact hx (by rw [← one_mul (φE x), show (1 : EE) = 0 from (isUnit_zero_iff.1 this).symm, zero_mul])

/-- Cancel a factor prime to the squared norm. -/
lemma cancel {x : PP} (hx : φE x ≠ 0) (n : ℕ) : ∀ y : PP, q16 ^ n ∣ x * y → q16 ^ n ∣ y := by
  induction n with
  | zero => intro y _; simp
  | succ n ih =>
    rintro y ⟨z, hz⟩
    have h0 : φE (x * y) = 0 := by rw [hz, map_mul, map_pow, φE_q16]; simp
    obtain ⟨c, rfl⟩ := φE_ker y (φmul h0 hx)
    have : x * c = q16 ^ n * z := mul_left_cancel₀ q16_ne (by rw [pow_succ'] at hz; linear_combination hz)
    obtain ⟨d, hd⟩ := ih c ⟨z, this⟩
    exact ⟨d, by rw [hd, pow_succ']; ring⟩

/-- Split off the powers of the squared norm. -/
lemma split_pow : ∀ (n : ℕ) (x : PP), x.totalDegree ≤ n → x ≠ 0 → ∃ (k : ℕ) (y : PP), x = q16 ^ k * y ∧ φE y ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx
    by_cases h : φE x = 0
    · obtain ⟨c, rfl⟩ := φE_ker x h
      have hc : c ≠ 0 := right_ne_zero_of_mul hx
      have hd := MvPolynomial.totalDegree_mul_of_isDomain q16_ne hc
      have h2 : q16.totalDegree ≠ 0 := by
        intro h0
        have h3 := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := q16)).1 h0
        have e1 := congrArg (MvPolynomial.eval (Pi.single 0 1 : Fin 16 → ℝ)) h3
        have e2 := congrArg (MvPolynomial.eval (0 : Fin 16 → ℝ)) h3
        rw [MvPolynomial.eval_C] at e1 e2
        rw [← e2] at e1
        simp [q16, Pi.single_apply] at e1
      obtain ⟨k, y, hy, hy0⟩ := ih c.totalDegree (by omega) c le_rfl hc
      exact ⟨k + 1, y, by rw [hy, pow_succ']; ring, hy0⟩
    · exact ⟨0, x, by simp, h⟩

section Fac
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma nilF (hι : Fintype.card ι ≤ 8) {S : Matrix ι ι EE} (hS : S.transpose = S) (h : S * S = 0) : S = 0 := by
  let e := Fintype.equivFin ι
  have := nil hι (S := S.submatrix e.symm e.symm) (by rw [transpose_submatrix, hS]) (by
    rw [submatrix_mul_equiv, h]; rfl)
  ext1 i j
  simpa using congrFun (congrFun this (e i)) (e j)

lemma nilN (hι : Fintype.card ι ≤ 8) {S : Matrix ι ι EE} (hS : S.transpose = S) : ∀ n, S ^ (2 ^ n) = 0 → S = 0
  | 0, h => by simpa using h
  | n + 1, h => nilN hι hS n (nilF hι (by rw [transpose_pow, hS]) (by rw [← pow_two, ← pow_mul, ← pow_succ]; exact h))

lemma sqz (hι : Fintype.card ι ≤ 8) {Z : Matrix (Fin 16) ι EE} (h : Z * Z.transpose = 0) : Z = 0 := by
  let e := Fintype.equivFin ι
  ext1 a i
  have := sqm hι (fun j => Z a (e.symm j)) (by
    have := congrFun (congrFun h a) a
    rw [Matrix.mul_apply] at this
    rw [Equiv.sum_comp e.symm fun j => Z a j * Z a j]
    exact this) (e i)
  simpa using this

lemma div_mat {a b : Type} {M : Matrix a b PP} (h : M.map φE = 0) : ∃ M', M = q16 • M' := by
  choose c hc using fun i j => φE_ker (M i j) (congrFun (congrFun h i) j)
  exact ⟨Matrix.of c, by ext1 i j; rw [Matrix.smul_apply, smul_eq_mul, of_apply, hc]⟩

/-- Descent: the denominator of a sum of at most eight squares can be taken prime to the squared norm. -/
lemma descent (hι : Fintype.card ι ≤ 8) {G : Matrix (Fin 16) (Fin 16) PP} : ∀ (k : ℕ) (y : PP) (Z : Matrix (Fin 16) ι PP),
    ((q16 ^ k * y) * (q16 ^ k * y)) • G = Z * Z.transpose → ∃ Z' : Matrix (Fin 16) ι PP, (y * y) • G = Z' * Z'.transpose
  | 0, y, Z, h => ⟨Z, by simpa using h⟩
  | k + 1, y, Z, h => by
    have h0 : Z.map φE = 0 := sqz hι (by
      have := congrArg (fun M => M.map φE.toRingHom) h
      simp only [Matrix.map_mul, smap] at this
      refine Eq.trans ?_ (this.symm.trans ?_)
      · rfl
      · rw [show φE.toRingHom (q16 ^ (k + 1) * y * (q16 ^ (k + 1) * y)) = 0 by
          change φE _ = 0
          simp [φE_q16], zero_smul])
    obtain ⟨Z1, rfl⟩ := div_mat h0
    refine descent hι k y Z1 ?_
    ext1 a b
    have := congrFun (congrFun h a) b
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul] at this ⊢
    refine mul_left_cancel₀ (mul_ne_zero q16_ne q16_ne) ?_
    rw [pow_succ'] at this
    linear_combination this

/-- If G is a sum of at most eight squares and is nilpotent on the null cone, then its powers are highly divisible. -/
theorem powers (hι : Fintype.card ι ≤ 8) {G : Matrix (Fin 16) (Fin 16) PP} {δ : PP} (hδ : δ ≠ 0) {Z : Matrix (Fin 16) ι PP}
    (h : (δ * δ) • G = Z * Z.transpose) {n : ℕ} (hn : (G.map φE.toRingHom) ^ n = 0) (j : ℕ) (a b : Fin 16) :
    q16 ^ j ∣ (G ^ (j + 1)) a b := by
  obtain ⟨k, y, rfl, hy⟩ := split_pow _ δ le_rfl hδ
  obtain ⟨Z, hZ⟩ := descent hι k y Z h
  obtain ⟨S, hS⟩ : ∃ S, S = Z.transpose * Z := ⟨_, rfl⟩
  have pw : ∀ i, (Z * Z.transpose) ^ (i + 1) = Z * S ^ i * Z.transpose := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ih, pow_succ S, hS]; simp only [Matrix.mul_assoc]
  have pw2 : ∀ i, S ^ (i + 1) = Z.transpose * (Z * Z.transpose) ^ i * Z := by
    intro i
    induction i with
    | zero => simp [hS]
    | succ i ih => rw [pow_succ, ih, pow_succ (Z * Z.transpose), hS]; simp only [Matrix.mul_assoc]
  have St : S.transpose = S := by rw [hS, transpose_mul, transpose_transpose]
  have S0 : S.map φE.toRingHom = 0 := by
    refine nilN hι (by rw [← transpose_map, St]) (n + 1) ?_
    have hz : (S.map φE.toRingHom) ^ (n + 1) = 0 := by
      have e1 : (S.map φE.toRingHom) ^ (n + 1) = (S ^ (n + 1)).map φE.toRingHom := (Matrix.map_pow S φE.toRingHom (n + 1)).symm
      rw [e1, pw2, ← hZ, smul_pow, Matrix.map_mul, Matrix.map_mul, smap, Matrix.map_pow, hn, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
    have hle : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
    exact pow_eq_zero_of_le hle hz
  obtain ⟨S', hS'⟩ := div_mat (M := S) S0
  have e : ((y * y) ^ (j + 1)) * (G ^ (j + 1)) a b = q16 ^ j * (Z * S' ^ j * Z.transpose) a b := by
    have := congrFun (congrFun (pw j) a) b
    rw [← hZ, smul_pow, hS', smul_pow, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply] at this
    exact this
  exact cancel (φpow (x := y * y) (fun h => hy (φmul h hy)) (j + 1)) j _ ⟨_, e⟩
end Fac
end KG

namespace KG
open Matrix

lemma gl_map {K L : Type*} [CommRing K] [CommRing L] (ψ : K →+* L) (A : Matrix (Fin 16) (Fin 16) K) (r : K) :
    ∀ l : List K, (gl A r l).map ψ = gl (A.map ψ) (ψ r) (l.map ψ)
  | [] => by simp [gl]
  | a :: l => by
    rw [gl, List.map_cons, gl, Matrix.map_mul, gl_map ψ A r l, Matrix.map_sub _ (map_sub ψ), smap, map_mul, Matrix.map_one _ (map_zero ψ) (map_one ψ)]

lemma gl_scale {K : Type*} [CommRing K] (A : Matrix (Fin 16) (Fin 16) K) (c : K) :
    ∀ l : List K, gl (c • A) c l = c ^ l.length • gl A 1 l
  | [] => by simp [gl]
  | a :: l => by
    rw [gl, gl, gl_scale A c l, List.length_cons, show c • A - (a * c) • (1 : Matrix (Fin 16) (Fin 16) K) = c • (A - (a * 1) • 1) by module,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']

lemma gl_zero {K : Type*} [CommRing K] (A : Matrix (Fin 16) (Fin 16) K) :
    ∀ l : List K, gl A 0 l = A ^ l.length
  | [] => by simp [gl]
  | a :: l => by rw [gl, gl_zero A l, mul_zero, zero_smul, sub_zero, List.length_cons, pow_succ']

lemma eval_q (r : ℝ) {v : Fin 16 → ℝ} (hv : v ⬝ᵥ v = 1) : MvPolynomial.eval (r • v) q16 = r * r := by
  have : MvPolynomial.eval (r • v) q16 = (r • v) ⬝ᵥ (r • v) := by simp [q16, dotProduct]
  rw [this, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]

lemma ext_unit {F H : PP} (h : ∀ (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 → MvPolynomial.eval (r • v) F = MvPolynomial.eval (r • v) H) : F = H := by
  refine MvPolynomial.funext fun u => ?_
  by_cases hu : u = 0
  · have := h 0 (Pi.single 0 1) (by simp)
    rw [zero_smul] at this
    rw [hu, this]
  · obtain ⟨r, v, -, hv, rfl⟩ := normalize hu
    exact h r v hv

section Conc
variable {τ : Finset ℝ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ} (hP : ∀ v, v ⬝ᵥ v = 1 → Pr τ fun t => E t v)
  {ν : ℝ → ℝ} {G : Matrix (Fin 16) (Fin 16) PP}
  (hG : ∀ (r : ℝ) v, v ⬝ᵥ v = 1 → G.map (MvPolynomial.eval (r • v)) = (r * r) • ∑ s ∈ τ, ν s • E s v)
include hP hG

lemma ev_gl (l : List ℝ) (r : ℝ) {v : Fin 16 → ℝ} (hv : v ⬝ᵥ v = 1) :
    (G * gl G q16 (l.map MvPolynomial.C)).map (MvPolynomial.eval (r • v)) =
      (r * r) ^ (l.length + 1) • ∑ s ∈ τ, (ν s * (l.map fun a => ν s - a * 1).prod) • E s v := by
  rw [Matrix.map_mul, gl_map, hG r v hv, eval_q r hv, List.map_map]
  have : (l.map ((MvPolynomial.eval (r • v)) ∘ MvPolynomial.C)) = l := by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun a _ => MvPolynomial.eval_C a
  rw [this, gl_scale, Matrix.smul_mul, Matrix.mul_smul, smul_smul, (hP v hv).gl_mul, pow_succ', ]

lemma nilG : ∃ n, (G.map φE.toRingHom) ^ n = 0 := by
  obtain ⟨l, hl⟩ : ∃ l, l = τ.toList.map ν := ⟨_, rfl⟩
  have h0 : G * gl G q16 (l.map MvPolynomial.C) = 0 := by
    ext1 a b
    refine ext_unit fun r v hv => ?_
    have := congrFun (congrFun (ev_gl hP hG l r hv) a) b
    rw [map_apply] at this
    rw [this, Finset.sum_eq_zero fun s hs => ?_]
    · simp
    · rw [List.prod_eq_zero (List.mem_map.2 ⟨ν s, by rw [hl]; exact List.mem_map_of_mem (Finset.mem_toList.2 hs), by ring⟩), mul_zero, zero_smul]
  refine ⟨l.length + 1, ?_⟩
  have := congrArg (fun M => M.map φE.toRingHom) h0
  simp only [Matrix.map_mul, gl_map] at this
  rw [show φE.toRingHom q16 = 0 from φE_q16, gl_zero, List.length_map, List.length_map, ← pow_succ'] at this
  rw [this]
  exact Matrix.map_zero _ (map_zero _)

omit hP hG in
lemma dvd_gl (hp : ∀ j a b, q16 ^ j ∣ (G ^ (j + 1)) a b) : ∀ (l : List PP) (j : ℕ) a b, q16 ^ (j + l.length) ∣ (G ^ (j + 1) * gl G q16 l) a b
  | [], j, a, b => by simpa [gl] using hp j a b
  | c :: l, j, a, b => by
    have e : G ^ (j + 1) * gl G q16 (c :: l) = G ^ (j + 1 + 1) * gl G q16 l - (c * q16) • (G ^ (j + 1) * gl G q16 l) := by
      rw [gl, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_succ, Matrix.sub_mul, Matrix.smul_mul]
    rw [e, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, List.length_cons]
    refine dvd_sub ?_ ?_
    · have := dvd_gl hp l (j + 1) a b
      rwa [show j + (l.length + 1) = j + 1 + l.length by ring]
    · obtain ⟨d, hd⟩ := dvd_gl hp l j a b
      exact ⟨c * d, by rw [hd]; ring⟩

/-- The filter of an eigenprojection is divisible by the needed power of the squared norm. -/
theorem conclude {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ 8) {δ : PP} (hδ : δ ≠ 0) {Z : Matrix (Fin 16) ι PP}
    (h : (δ * δ) • G = Z * Z.transpose) (h0 : ∀ s ∈ τ, ν s ≠ 0) (hi : ∀ s ∈ τ, ∀ t ∈ τ, s ≠ t → ν s ≠ ν t) {t : ℝ} (ht : t ∈ τ)
    {F : Matrix (Fin 16) (Fin 16) PP} {κ : ℝ}
    (hF : ∀ (r : ℝ) v, v ⬝ᵥ v = 1 → F.map (MvPolynomial.eval (r • v)) = ((r * r) ^ (τ.card + 1) * κ) • E t v) (a b : Fin 16) :
    q16 ^ τ.card ∣ F a b := by
  obtain ⟨n, hn⟩ := nilG hP hG
  have hp := powers hι hδ h hn
  obtain ⟨l, hl⟩ : ∃ l, l = (τ.erase t).toList.map ν := ⟨_, rfl⟩
  have hlen : l.length + 1 = τ.card := by
    rw [hl, List.length_map, Finset.length_toList, Finset.card_erase_add_one ht]
  obtain ⟨c, hc⟩ : ∃ c, c = ν t * (l.map fun a => ν t - a * 1).prod := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero (h0 t ht) (List.prod_ne_zero ?_)
    rw [hl, List.map_map, List.mem_map]
    rintro ⟨s, hs, he⟩
    have hs' := Finset.mem_erase.1 (Finset.mem_toList.1 hs)
    exact hi t ht s hs'.2 hs'.1.symm (by simpa [sub_eq_zero] using he)
  have e : F a b = MvPolynomial.C (κ * c⁻¹) * (q16 * (G * gl G q16 (l.map MvPolynomial.C)) a b) := by
    refine ext_unit fun r v hv => ?_
    have h1 := congrFun (congrFun (hF r v hv) a) b
    have h2 := congrFun (congrFun (ev_gl hP hG l r hv) a) b
    rw [Finset.sum_eq_single_of_mem t ht fun s hs hst => ?_, ← hc, hlen] at h2
    · rw [map_apply] at h1 h2
      rw [h1, map_mul, MvPolynomial.eval_C, map_mul, h2, eval_q r hv]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [pow_succ]; field_simp
    · rw [List.prod_eq_zero (List.mem_map.2 ⟨ν s, by rw [hl]; exact List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hst, hs⟩)), by ring⟩),
        mul_zero, zero_smul]
  obtain ⟨d, hd⟩ := dvd_gl hp (l.map MvPolynomial.C) 0 a b
  rw [zero_add, pow_one, zero_add, List.length_map] at hd
  rw [e, hd, ← hlen, pow_succ]
  exact ⟨MvPolynomial.C (κ * c⁻¹) * d, by ring⟩
end Conc
end KG

namespace KG
open Matrix

/-- The spectral data of the Jacobi operators. -/
private def Spec (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
    (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
    (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
    ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u

lemma Spec.pr {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h : Spec R σ m E) {τ : Finset ℝ} (hτ : τ ⊆ σ) (v : Fin 16 → ℝ) (hv : v ⬝ᵥ v = 1) : Pr τ fun t => E t v :=
  ⟨fun t ht => ((h v hv).1 t (hτ ht)).1, fun t ht => ((h v hv).1 t (hτ ht)).2.1, fun s hs t ht hst => (h v hv).2.1 s (hτ hs) t (hτ ht) hst⟩

lemma Spec.dec {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h : Spec R σ m E) (hR1 : ∀ i j k l, R i j k l = -R j i k l) (u : Fin 16 → ℝ) (hu : u ⬝ᵥ u = 1) :
    (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) = ∑ t ∈ σ, t • E t u := by
  have hJu : ∀ u : Fin 16 → ℝ,
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec u = 0 := by
    intro u
    ext l
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    have e : ∑ i, (∑ j, ∑ k, u j * u k * R i j k l) * u i =
        -∑ i, (∑ j, ∑ k, u j * u k * R i j k l) * u i := by
      conv_lhs => simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [hR1 j i k l]
      ring
    linarith
  obtain ⟨k1, k2, k3⟩ := h u hu
  have e4 : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * (1 - vecMulVec u u) =
      Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hJu]
    simp
  conv_lhs => rw [← e4, ← k3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => (k1 s hs).2.2.2

theorem setup {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : Spec R σ m E) {α : ℝ} (hα : α ∈ σ) (ε : ℝ) :
    ∃ T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ,
      (∀ u v, T u v = T v u) ∧ (∀ u v, (T u v).transpose = T u v) ∧
      (∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v) ∧
      ∀ u, u ⬝ᵥ u = 1 → T u u = ∑ s ∈ σ.erase α, (ε * (s - α)) • E s u := by
  obtain ⟨hR1, hR2, hR3⟩ := hR
  let I : Matrix (Fin 16) (Fin 16) ℝ := 1
  have hI : ∀ a b, I a b = I b a := fun a b => congrFun (congrFun
    (transpose_one (n := Fin 16) (α := ℝ)).symm a) b
  let R' : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun i j k l =>
    ε * (R i j k l - α * (I l i * I j k - I l j * I i k))
  obtain ⟨T, hTu, hs, ht, hp⟩ := bil (R := R')
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) =
        -(ε * (R j i k l - α * (I l j * I i k - I l i * I j k)))
      linear_combination ε * hR1 i j k l)
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) =
        -(ε * (R i j l k - α * (I k i * I j l - I k j * I i l)))
      rw [hI k i, hI j l, hI k j, hI i l]
      linear_combination ε * hR2 i j k l)
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) +
        ε * (R j k i l - α * (I l j * I k i - I l k * I j i)) +
        ε * (R k i j l - α * (I l k * I i j - I l i * I k j)) = 0
      rw [hI k i, hI j i, hI k j]
      linear_combination ε * hR3 i j k l)
  -- the shifted Jacobi operator
  have hsh : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → T u u =
      ε • ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) - α • (1 - vecMulVec u u)) := by
    intro u hu
    rw [hTu]
    ext l i
    have e1 : ∑ j, ∑ k, u j * u k * I j k = 1 := by
      rw [← hu]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [I, Matrix.one_apply]
    have e2 : ∑ j, ∑ k, u j * u k * (I l j * I i k) = u l * u i := by
      simp [I, Matrix.one_apply]
    simp only [of_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    have e3 : ∑ j, ∑ k, u j * u k * R' i j k l = ε * ((∑ j, ∑ k, u j * u k * R i j k l) -
        α * (I l i * (∑ j, ∑ k, u j * u k * I j k) - ∑ j, ∑ k, u j * u k * (I l j * I i k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      show u j * u k * (ε * (R i j k l - α * (I l i * I j k - I l j * I i k))) = _
      ring
    rw [e3, e1, e2, mul_one]
  refine ⟨T, hs, ht, hp, fun u hu => ?_⟩
  rw [hsh u hu, h.dec hR1 u hu, ← (h u hu).2.2, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.add_sum_erase σ _ hα, sub_self, smul_zero, zero_add]
  exact Finset.sum_congr rfl fun s _ => by module

lemma sc (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ) (r : ℝ) (v : Fin 16 → ℝ) : T (r • v) (r • v) = (r * r) • T v v := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]

/-- The constant rank and the kernel polynomial of a shifted family. -/
theorem consts {T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ} {τ : Finset ℝ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (hP : ∀ v, v ⬝ᵥ v = 1 → Pr τ fun t => E t v) {μ : ℝ → ℝ} (h0 : ∀ s ∈ τ, μ s ≠ 0) (hT : ∀ u, u ⬝ᵥ u = 1 → T u u = ∑ s ∈ τ, μ s • E s u)
    {m : ℝ → ℕ} (hm : ∀ u, u ⬝ᵥ u = 1 → ∀ s ∈ τ, (E s u).trace = m s) :
    (∀ u, u ≠ 0 → (T u u).rank = ∑ s ∈ τ, m s) ∧ ∃ G : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ (m k : ℕ) (F : (Fin m → ℝ) × (Fin k → ℝ) → Fin 16 → ℝ), ContDiff ℝ 1 F → ∀ a b, ContDiff ℝ 1 fun z => G (F z) a b) ∧
      (∀ w, T w w * G w = 0) ∧ (∀ w u, w ≠ 0 → (T w w).mulVec u = 0 → ∃ c : ℝ, c ≠ 0 ∧ (G w).mulVec u = c • u) := by
  constructor
  · intro u hu
    obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hu
    have := (hP v hv).rank μ h0
    rw [sc, rank_smul' _ (mul_ne_zero hr0 hr0), hT v hv]
    rw [Finset.sum_congr rfl fun s hs => hm v hv s hs] at this
    exact_mod_cast this
  refine ⟨fun w => gl (T w w) (w ⬝ᵥ w) (τ.toList.map μ), fun m k F hF a b => ?_, fun w => ?_, fun w u hw hu => ?_⟩
  · have hc := contDiff_pi.1 hF
    refine gl_smooth (fun z => T (F z) (F z)) (fun z => F z ⬝ᵥ F z) (fun a b => ?_) ?_ _ a b
    · have : ∀ z, T (F z) (F z) a b = ∑ i, ∑ j, F z i * (F z j * T (Pi.single i 1) (Pi.single j 1) a b) := by
        intro z
        conv_lhs => rw [vec_sum (F z)]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      simp only [this]
      exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hc i).mul ((hc j).mul contDiff_const)
    · simp only [dotProduct]
      exact ContDiff.sum fun i _ => (hc i).mul (hc i)
  · by_cases hw : w = 0
    · subst hw; simp
    obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
    have e : (r • v) ⬝ᵥ (r • v) = r * r := by rw [smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]
    show T (r • v) (r • v) * gl (T (r • v) (r • v)) ((r • v) ⬝ᵥ (r • v)) _ = 0
    rw [sc, e, gl_scale, Matrix.smul_mul, Matrix.mul_smul, hT v hv, (hP v hv).gl_kill μ μ _ fun s hs => List.mem_map_of_mem (Finset.mem_toList.2 hs), smul_zero, smul_zero]
  · refine gl_ker _ _ (fun h => hw (dotProduct_self_eq_zero.1 h)) hu _ fun a ha => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    exact h0 s (Finset.mem_toList.1 hs)

lemma Spec.count {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h : Spec R σ m E) : ∑ t ∈ σ, m t = 15 := by
  have he : (Pi.single 0 1 : Fin 16 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  obtain ⟨k1, -, k3⟩ := h _ he
  have e1 := congrArg Matrix.trace k3
  rw [trace_sum, Finset.sum_congr rfl fun t ht => (k1 t ht).2.2.1, trace_sub, trace_one, trace_vecMulVec, he, Fintype.card_fin] at e1
  have e2 : ((∑ t ∈ σ, m t : ℕ) : ℝ) = ((15 : ℕ) : ℝ) := by push_cast; rw [e1]; norm_num
  exact_mod_cast e2
end KG

namespace KG.J
open MvPolynomial
private abbrev V := Fin 16 → ℝ
private abbrev Tensor := Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ
private abbrev P := MvPolynomial (Fin 16) ℝ
private abbrev PM := Matrix (Fin 16) (Fin 16) P

private noncomputable def polyNorm : P := ∑ i : Fin 16, X i * X i

private noncomputable def polyJac (R : Tensor) : PM :=
  Matrix.of fun l i => ∑ j, ∑ k, X j * X k * C (R i j k l)

private noncomputable def polyTangent : PM := polyNorm • 1 - Matrix.vecMulVec X X

private noncomputable def polyFilter (R : Tensor) : List ℝ → PM
  | [] => polyTangent
  | a :: L => (polyJac R - (C a * polyNorm) • 1) * polyFilter R L

private abbrev Rest := MvPolynomial (Fin 15) ℝ

private noncomputable def restNorm : Rest := ∑ i : Fin 15, MvPolynomial.X i * MvPolynomial.X i

theorem split_norm :
    finSuccEquiv ℝ 15 polyNorm = Polynomial.X ^ 2 + Polynomial.C restNorm := by
  rw [polyNorm, Fin.sum_univ_succ]
  simp only [map_add, map_sum, map_mul, finSuccEquiv_X_zero, finSuccEquiv_X_succ, restNorm, pow_two]

private noncomputable def slice (p : P) (u : Fin 15 → ℝ) : Polynomial ℂ :=
  (finSuccEquiv ℝ 15 p).map (Complex.ofRealHom.comp (MvPolynomial.eval u))

/-- Fix the last fifteen coordinates at positive real values. At each root of the
specialized squared norm, the derivatives in the first coordinate vanish below order d. -/
private def VanishesTo (d : ℕ) (p : P) : Prop :=
  ∀ (u : Fin 15 → ℝ), (∀ i, 0 < u i) → ∀ z : ℂ,
    z ^ 2 = -(↑(∑ i, u i * u i) : ℂ) → ∀ k < d,
      (Polynomial.derivative^[k] (slice p u)).eval z = 0

theorem jets_of_dvd_norm_pow {d : ℕ} {p : P} (h : polyNorm ^ d ∣ p) : VanishesTo d p := by
  intro u _ z hz k hk
  let r : ℂ := ↑(∑ i, u i * u i : ℝ)
  let f := Complex.ofRealHom.comp (MvPolynomial.eval u)
  have hn : (finSuccEquiv ℝ 15 polyNorm).map f =
      Polynomial.X ^ 2 + Polynomial.C r := by
    rw [split_norm, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    congr 1
    simp [f, r, restNorm]
  obtain ⟨g, hg⟩ := h
  have hfac : (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (-z)) =
      Polynomial.X ^ 2 + Polynomial.C r := by
    rw [map_neg]
    have he : (Polynomial.C z)^2 = -(Polynomial.C r) := by rw [← map_pow, hz, map_neg]
    linear_combination -he
  have hP : (Polynomial.X - Polynomial.C z) ^ d ∣ slice p u := by
    refine ⟨(Polynomial.X - Polynomial.C (-z)) ^ d * slice g u, ?_⟩
    simp only [slice, hg, map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow]
    change (Polynomial.map f (finSuccEquiv ℝ 15 polyNorm)) ^ d * _ = _
    rw [hn, ← hfac, mul_pow, mul_assoc]
  exact Polynomial.dvd_iff_isRoot.mp ((dvd_pow_self _ (Nat.sub_ne_zero_of_lt hk)).trans
    (Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd k hP))


open Matrix

lemma ev_filter {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → V → Matrix (Fin 16) (Fin 16) ℝ}
    (hR1 : ∀ i j k l, R i j k l = -R j i k l) (h : Spec R σ m E) (r : ℝ) {v : V} (hv : v ⬝ᵥ v = 1) : ∀ L : List ℝ,
    (polyFilter R L).map (eval (r • v)) = (r * r) ^ (L.length + 1) • ∑ s ∈ σ, (L.map fun a => s - a).prod • E s v
  | [] => by
    have hn : eval (r • v) polyNorm = r * r := eval_q r hv
    have h1 : ∑ s ∈ σ, (([] : List ℝ).map fun a => s - a).prod • E s v = 1 - vecMulVec v v := by
      rw [← (h v hv).2.2]; exact Finset.sum_congr rfl fun s _ => by simp
    rw [h1]
    ext l i
    by_cases e : l = i <;> simp [polyFilter, polyTangent, hn, Matrix.vecMulVec_apply, e, Matrix.one_apply] <;> ring
  | a :: L => by
    have hn : eval (r • v) polyNorm = r * r := eval_q r hv
    have e2 : (polyJac R - (C a * polyNorm) • 1).map (eval (r • v)) = (r * r) • ((Matrix.of fun l i => ∑ j, ∑ k, v j * v k * R i j k l) - a • 1) := by
      ext l i
      have : ∑ j, ∑ k, r * v j * (r * v k) * R i j k l = r * r * ∑ j, ∑ k, v j * v k * R i j k l := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hn, eval_C, mul_sub, ← this]
      congr 1
      · simp [polyJac]
      · by_cases e : l = i <;> simp [Matrix.one_apply, e] <;> ring
    rw [polyFilter, Matrix.map_mul, e2, ev_filter hR1 h r hv L, Matrix.smul_mul, Matrix.mul_smul, smul_smul, List.length_cons, pow_succ' _ (L.length + 1)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Matrix.mul_smul, Matrix.sub_mul, ((h v hv).1 s hs).2.2.2, Matrix.smul_mul, Matrix.one_mul, ← sub_smul, smul_smul, List.map_cons, List.prod_cons, mul_comm]
end KG.J

namespace KG.J
open Matrix MvPolynomial

lemma ev_single {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → V → Matrix (Fin 16) (Fin 16) ℝ}
    (hR1 : ∀ i j k l, R i j k l = -R j i k l) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ) : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ (r : ℝ) (v : V), v ⬝ᵥ v = 1 →
    (polyFilter R (σ.erase t).toList).map (eval (r • v)) = ((r * r) ^ ((σ.erase t).card + 1) * κ) • E t v := by
  refine ⟨((σ.erase t).toList.map fun a => t - a).prod, List.prod_ne_zero ?_, fun r v hv => ?_⟩
  · rw [List.mem_map]
    rintro ⟨s, hs, he⟩
    exact (Finset.mem_erase.1 (Finset.mem_toList.1 hs)).1 (sub_eq_zero.1 he).symm
  · rw [ev_filter hR1 h r hv, Finset.length_toList, Finset.sum_eq_single_of_mem t ht fun s hs hst => ?_, smul_smul]
    rw [List.prod_eq_zero (List.mem_map.2 ⟨s, Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hst, hs⟩), sub_self s⟩), zero_smul]

lemma vanish {d : ℕ} {p : P} (h : q16 ^ d ∣ p) : VanishesTo d p := jets_of_dvd_norm_pow h

/-- The extreme case: all other eigenvalues lie on one side of the large one. -/
theorem extreme {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → V → Matrix (Fin 16) (Fin 16) ℝ}
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : Spec R σ m E) {α : ℝ} (hα : α ∈ σ) (h7 : 7 ≤ m α) (h1 : ∀ t ∈ σ, 1 ≤ m t) (ε : ℝ) (hε : ∀ s ∈ σ.erase α, 0 < ε * (s - α))
    {t : ℝ} (ht : t ∈ σ.erase α) (a b : Fin 16) : q16 ^ (σ.erase α).card ∣ polyFilter R (σ.erase t).toList a b := by
  obtain ⟨T, hs, hy, hp, hT⟩ := setup hR h hα ε
  have hP := h.pr (Finset.erase_subset α σ)
  have h0 : ∀ s ∈ σ.erase α, ε * (s - α) ≠ 0 := fun s hs => (hε s hs).ne'
  obtain ⟨hr, G, g1, g2, g3⟩ := consts hP h0 hT (m := m) fun u hu s hs => ((h u hu).1 s (Finset.mem_of_mem_erase hs)).2.2.1
  have hc := h.count
  rw [← Finset.add_sum_erase σ m hα] at hc
  have hge : 1 ≤ ∑ s ∈ σ.erase α, m s := (h1 t (Finset.mem_of_mem_erase ht)).trans (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) ht)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hge
  rw [hn] at hr
  have he : (Pi.single 0 1 : V) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have hX : (Pi.single 0 1 : V) ≠ 0 := by
    intro h; rw [h] at he; simp at he
  obtain ⟨C, hC⟩ := half (hy (Pi.single 0 1) (Pi.single 0 1)) (hr _ hX) (by
    intro z
    rw [hT _ he, Matrix.sum_mulVec, sum_dotProduct]
    refine Finset.sum_nonneg fun s hs => ?_
    rw [Matrix.smul_mulVec, smul_dotProduct]
    refine mul_nonneg (hε s hs).le ?_
    have q1 := (hP _ he).s s hs
    have q2 := (hP _ he).i s hs
    have : E s (Pi.single 0 1) *ᵥ z ⬝ᵥ z = E s (Pi.single 0 1) *ᵥ z ⬝ᵥ E s (Pi.single 0 1) *ᵥ z := by
      conv_lhs => rw [← q2, ← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, q1]
    rw [this]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  obtain ⟨δ, N, hδ, hN⟩ := factorD T hs hy hp G (m := n) (k := 15 - n) (by omega) (by omega) hr (g1 n (15 - n)) g2 g3 (ι := Fin (n + 1))
    (Fintype.card_fin _) hX C (fun _ => 1) (fun _ => one_mul 1) (fun z => by rw [← hC z]; exact Finset.sum_congr rfl fun s _ => one_mul _)
  have hN' : (δ * δ) • pA T = N * N.transpose := by
    rw [hN]
    have : (diagonal (fun _ => MvPolynomial.C 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin 16) ℝ)) = 1 := by
      rw [map_one]; exact diagonal_one
    rw [this, Matrix.mul_one]
  obtain ⟨κ, -, hκ⟩ := ev_single hR.1 h (Finset.mem_of_mem_erase ht)
  have ec : (σ.erase t).card = (σ.erase α).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase ht), Finset.card_erase_of_mem hα]
  rw [ec] at hκ
  refine conclude hP (ν := fun s => ε * (s - α)) (fun r v hv => ?_) (by rw [Fintype.card_fin]; omega) hδ hN' h0 (fun s hs t ht hst he => ?_) ht hκ a b
  · rw [pA_eval, sc, hT v hv]
  · have e0 : ε ≠ 0 := fun h => by have := hε s hs; rw [h, zero_mul] at this; exact lt_irrefl _ this
    exact hst (by have := mul_left_cancel₀ e0 he; linarith)

/-- A quadratic projection gives the divisibility at once. -/
theorem quadratic {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → V → Matrix (Fin 16) (Fin 16) ℝ}
    (hR1 : ∀ i j k l, R i j k l = -R j i k l) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ) (B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ)
    (hB : ∀ u : V, ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u) (a b : Fin 16) :
    q16 ^ (σ.erase t).card ∣ polyFilter R (σ.erase t).toList a b := by
  obtain ⟨κ, -, hκ⟩ := ev_single hR1 h ht
  refine ⟨MvPolynomial.C κ * ∑ j, ∑ k, MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.C (B b a j k), ext_unit fun r v hv => ?_⟩
  have := congrFun (congrFun (hκ r v hv) a) b
  rw [Matrix.map_apply] at this
  rw [this, ← hB v hv, map_mul, map_pow, eval_q r hv, map_mul, MvPolynomial.eval_C, pow_succ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have e : (MvPolynomial.eval (r • v)) (∑ j, ∑ k, MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.C (B b a j k)) = r * r * ∑ j, ∑ k, v j * v k * B b a j k := by
    simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]; ring

lemma cont {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → V → Matrix (Fin 16) (Fin 16) ℝ}
    (hR1 : ∀ i j k l, R i j k l = -R j i k l) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ) :
    Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.val := by
  obtain ⟨κ, k0, hκ⟩ := ev_single hR1 h ht
  have e : (fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.val) = fun u => κ⁻¹ • (polyFilter R (σ.erase t).toList).map (eval u.val) := by
    funext u
    have := hκ 1 u.val u.2
    rw [one_smul, one_mul, one_pow, one_mul] at this
    rw [this, smul_smul, inv_mul_cancel₀ k0, one_smul]
  rw [e]
  have c : Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => (polyFilter R (σ.erase t).toList).map (eval u.val) :=
    continuous_matrix fun a b => (MvPolynomial.continuous_eval (polyFilter R (σ.erase t).toList a b)).comp continuous_subtype_val
  exact continuous_matrix fun a b => continuous_const.mul (c.matrix_elem a b)
end KG.J

namespace KG
open Matrix

/-- One step of the cancellation of a negative unit vector from a diagonal form. -/
lemma peel {K : Type*} [Field K] [CharZero K] {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (M : Matrix n ι K) (D : ι → K) (hD : ∀ i, D i * D i * D i = D i) (i0 : ι) (h0 : D i0 = -1) (e : n → K)
    (he : (M * diagonal D * M.transpose).mulVec e ⬝ᵥ e = -1) :
    ∃ M' : Matrix n ι K, M * diagonal D * M.transpose + vecMulVec ((M * diagonal D * M.transpose).mulVec e) ((M * diagonal D * M.transpose).mulVec e) =
      M' * diagonal (Function.update D i0 0) * M'.transpose := by
  obtain ⟨h, hh, hs, hq, h1⟩ : ∃ h : ι → K, vecMulVec ((M * diagonal D * M.transpose).mulVec e) ((M * diagonal D * M.transpose).mulVec e) = M * vecMulVec h h * M.transpose ∧
      (∀ i, D i * D i * h i = h i) ∧ ∑ i, D i * h i * h i = -1 ∧ h i0 ≠ 1 := by
    let g : ι → K := fun i => D i * (M.transpose.mulVec e) i
    have a1 : (M * diagonal D * M.transpose).mulVec e = M.mulVec g := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; congr 1; funext i; rw [mulVec_diagonal]
    have a2 : ∑ i, D i * g i * g i = -1 := by
      rw [a1, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at he
      rw [← he]
      refine Finset.sum_congr rfl fun i _ => ?_
      show D i * (D i * _) * (D i * _) = _ * (D i * _)
      linear_combination ((M.transpose.mulVec e) i * (M.transpose.mulVec e) i) * hD i
    have a3 : ∀ i, D i * D i * g i = g i := fun i => by
      show D i * D i * (D i * _) = D i * _
      linear_combination ((M.transpose.mulVec e) i) * hD i
    have a4 : ∀ x : ι → K, vecMulVec (M.mulVec x) (M.mulVec x) = M * vecMulVec x x * M.transpose := fun x => by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
    by_cases hg : g i0 = 1
    · refine ⟨-g, ?_, fun i => ?_, ?_, ?_⟩
      · rw [a1, a4, Matrix.neg_vecMulVec, Matrix.vecMulVec_neg, neg_neg]
      · rw [Pi.neg_apply, mul_neg, a3]
      · rw [← a2]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply]; ring
      · rw [Pi.neg_apply, hg]; norm_num
    · exact ⟨g, by rw [a1, a4], a3, a2, hg⟩
  let w : ι → K := fun i => (Pi.single i0 1 : ι → K) i - h i
  let c : K := h i0 - 1
  have hc : c ≠ 0 := sub_ne_zero.2 h1
  have w1 : ∀ i, D i * D i * w i = w i := fun i => by
    show D i * D i * (_ - _) = _ - _
    by_cases hi : i = i0
    · subst hi; rw [mul_sub, hs, h0, Pi.single_eq_same]; ring
    · rw [mul_sub, hs, Pi.single_eq_of_ne hi]; ring
  have w2 : ∑ i, D i * w i * w i = 2 * c := by
    have : ∀ i, D i * w i * w i = D i * h i * h i + (Pi.single i0 1 : ι → K) i * (D i * (1 - 2 * h i)) := fun i => by
      show D i * (_ - _) * (_ - _) = _
      by_cases hi : i = i0
      · subst hi; rw [Pi.single_eq_same]; ring
      · rw [Pi.single_eq_of_ne hi]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, hq]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, h0]
    show _ = 2 * (h i0 - 1)
    ring
  let U : Matrix ι ι K := Matrix.of fun a i => (1 : Matrix ι ι K) a i - c⁻¹ * w a * w i * D i
  have key : U * diagonal (Function.update D i0 0) * U.transpose = diagonal D + vecMulVec h h := by
    have k1 : ∀ i, Function.update D i0 0 i = D i + (Pi.single i0 1 : ι → K) i := fun i => by
      by_cases hi : i = i0
      · subst hi; rw [Function.update_self, h0, Pi.single_eq_same]; ring
      · rw [Function.update_of_ne hi, Pi.single_eq_of_ne hi, add_zero]
    ext a b
    have k2 : (U * diagonal (Function.update D i0 0) * U.transpose) a b = ∑ i, U a i * (D i + (Pi.single i0 1 : ι → K) i) * U b i := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal, k1, transpose_apply]
    have k3 : ∀ x, U x i0 = h x := fun x => by
      show (1 : Matrix ι ι K) x i0 - c⁻¹ * ((Pi.single i0 1 : ι → K) x - h x) * ((Pi.single i0 1 : ι → K) i0 - h i0) * D i0 = h x
      have : ((Pi.single i0 1 : ι → K) i0 - h i0) = - c := by rw [Pi.single_eq_same]; show _ = -(h i0 - 1); ring
      rw [this, h0, Matrix.one_apply, Pi.single_apply]
      field_simp; ring
    have k4 : ∑ i, U a i * D i * U b i = diagonal D a b := by
      have : ∀ i, U a i * D i * U b i = (1 : Matrix ι ι K) a i * (D i * (1 : Matrix ι ι K) b i) - (1 : Matrix ι ι K) a i * (c⁻¹ * w b * (D i * D i * w i)) - (1 : Matrix ι ι K) b i * (c⁻¹ * w a * (D i * D i * w i))
          + c⁻¹ * c⁻¹ * w a * w b * (D i * (D i * D i * w i) * w i) := fun i => by
        show (_ - _) * D i * (_ - _) = _
        ring
      simp only [this, w1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, w2]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero, diagonal_apply]
      have : c⁻¹ * c⁻¹ * w a * w b * (2 * c) = 2 * c⁻¹ * w a * w b := by field_simp
      rw [this]
      by_cases hab : a = b
      · subst hab; simp; ring
      · simp [hab, Ne.symm hab]; ring
    rw [k2, Matrix.add_apply, vecMulVec_apply, ← k4]
    simp only [mul_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, k3]
  refine ⟨M * U, ?_⟩
  rw [hh, ← Matrix.add_mul, ← Matrix.mul_add, ← key, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Cancellation of an orthonormal negative family. -/
lemma peels {K : Type*} [Field K] [CharZero K] {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (A : Matrix n n K) (hA : A.transpose = A) (M : Matrix n ι K) (D : ι → K) (hD : ∀ i, D i * D i = 1) (h : A = M * diagonal D * M.transpose) (e : ι → n → K) (J : Finset ι)
    (h0 : ∀ i ∈ J, D i = -1) (he : ∀ i ∈ J, A.mulVec (e i) ⬝ᵥ e i = -1) (ho : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → A.mulVec (e i) ⬝ᵥ e j = 0) :
    ∃ M' : Matrix n ι K, A + ∑ i ∈ J, vecMulVec (A.mulVec (e i)) (A.mulVec (e i)) = M' * diagonal (fun i => if i ∈ J then 0 else D i) * M'.transpose := by
  induction J using Finset.induction_on with
  | empty => exact ⟨M, by simp [h]⟩
  | insert j J hj ih =>
    obtain ⟨N, hN⟩ := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => he i (Finset.mem_insert_of_mem hi))
      fun i hi k hk => ho i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk)
    have e1 : (A + ∑ i ∈ J, vecMulVec (A.mulVec (e i)) (A.mulVec (e i))).mulVec (e j) = A.mulVec (e j) := by
      rw [Matrix.add_mulVec, Matrix.sum_mulVec, Finset.sum_eq_zero fun i hi => ?_, add_zero]
      rw [Matrix.vecMulVec_mulVec, ho i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_self _ _) fun h => hj (h ▸ hi)]
      simp
    have e2 := peel N (fun i => if i ∈ J then 0 else D i) (fun i => by
      by_cases hi : i ∈ J
      · simp [hi]
      · simp only [hi, if_false]; rw [hD, one_mul]) j (by simp only [hj, if_false]; exact h0 j (Finset.mem_insert_self _ _)) (e j)
      (by rw [← hN, e1]; exact he j (Finset.mem_insert_self _ _))
    obtain ⟨M', hM'⟩ := e2
    refine ⟨M', ?_⟩
    rw [← hN, e1] at hM'
    rw [Finset.sum_insert hj, add_comm (vecMulVec _ _), ← add_assoc, hM']
    congr 3
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi]; simp [hi]
end KG

namespace KG
open Matrix

section
variable {K : Type} [Field K] [CharZero K] [Algebra PP K] [IsFractionRing PP K]

/-- If a matrix is the squared norm times a sum of at most eight squares of rational functions,
then the squared norm divides it. -/
lemma divP {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ 8) {A : Matrix (Fin 16) (Fin 16) PP} : ∀ (k : ℕ) (y : PP) (Z : Matrix (Fin 16) ι PP),
    φE y ≠ 0 → ((q16 ^ k * y) * (q16 ^ k * y)) • A = q16 • (Z * Z.transpose) → ∃ (G : Matrix (Fin 16) (Fin 16) PP) (Z' : Matrix (Fin 16) ι PP), A = q16 • G ∧ (y * y) • G = Z' * Z'.transpose
  | 0, y, Z, hy, h => by
    have h0 : A.map φE = 0 := by
      ext1 a b
      have := congrFun (congrFun h a) b
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, pow_zero, one_mul] at this
      refine φmul (x := y * y) ?_ (fun h => hy (φmul h hy))
      rw [this, map_mul, φE_q16, zero_mul]
    obtain ⟨G, rfl⟩ := div_mat h0
    refine ⟨G, Z, rfl, ?_⟩
    ext1 a b
    have := congrFun (congrFun h a) b
    simp only [Matrix.smul_apply, smul_eq_mul, pow_zero, one_mul] at this ⊢
    refine mul_left_cancel₀ q16_ne ?_
    linear_combination this
  | k + 1, y, Z, hy, h => by
    have h1 : Z * Z.transpose = (q16 * ((q16 ^ k * y) * (q16 ^ k * y))) • A := by
      ext1 a b
      have := congrFun (congrFun h a) b
      simp only [Matrix.smul_apply, smul_eq_mul] at this ⊢
      refine mul_left_cancel₀ q16_ne ?_
      rw [pow_succ'] at this
      linear_combination -this
    have h0 : Z.map φE = 0 := sqz hι (by
      have := congrArg (fun M => M.map φE.toRingHom) h1
      simp only [Matrix.map_mul, smap] at this
      refine Eq.trans ?_ (this.trans ?_)
      · rfl
      · rw [show φE.toRingHom (q16 * ((q16 ^ k * y) * (q16 ^ k * y))) = 0 by
          change φE _ = 0
          rw [map_mul, φE_q16, zero_mul], zero_smul])
    obtain ⟨Z1, rfl⟩ := div_mat h0
    refine divP hι k y Z1 hy ?_
    ext1 a b
    have := congrFun (congrFun h a) b
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul] at this ⊢
    refine mul_left_cancel₀ (mul_ne_zero q16_ne q16_ne) ?_
    rw [pow_succ'] at this
    linear_combination this

/-- A small shift that keeps signs and separates the values. -/
lemma eta (τ : Finset ℝ) (μ : ℝ → ℝ) (h0 : ∀ s ∈ τ, μ s ≠ 0) (hi : ∀ s ∈ τ, ∀ t ∈ τ, s ≠ t → μ s ≠ μ t) :
    ∃ η : ℝ, (∀ s ∈ τ, 0 < μ s * (μ s - η)) ∧ ∀ s ∈ τ, ∀ t ∈ τ, s ≠ t → μ s * (μ s - η) ≠ μ t * (μ t - η) := by
  obtain ⟨ρ, hρ, hr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ τ, ρ ≤ |μ s| := by
    clear hi
    induction τ using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a τ _ ih =>
      obtain ⟨ρ, h1, h2⟩ := ih fun s hs => h0 s (Finset.mem_insert_of_mem hs)
      refine ⟨min ρ |μ a|, lt_min h1 (abs_pos.2 (h0 a (Finset.mem_insert_self _ _))), fun s hs => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h2 s hs)
  obtain ⟨η, hη, hn⟩ := (Set.Ioo_infinite hρ).exists_notMem_finset ((τ ×ˢ τ).image fun p => μ p.1 + μ p.2)
  refine ⟨η, fun s hs => ?_, fun s hs t ht hst he => ?_⟩
  · have := hr s hs
    rcases lt_or_gt_of_ne (h0 s hs) with hl | hl
    · exact mul_pos_of_neg_of_neg hl (by have := hη.1; linarith)
    · rw [abs_of_pos hl] at this
      exact mul_pos hl (by have := hη.2; linarith)
  · have : (μ s - μ t) * (μ s + μ t - η) = 0 := by linear_combination he
    rcases mul_eq_zero.1 this with h | h
    · exact hi s hs t ht hst (sub_eq_zero.1 h)
    · exact hn (Finset.mem_image.2 ⟨(s, t), Finset.mem_product.2 ⟨hs, ht⟩, sub_eq_zero.1 h⟩)

/-- Clear the denominators of a matrix of rational functions. -/
lemma clear_den {ι : Type} [Fintype ι] (Y : Matrix (Fin 16) ι K) :
    ∃ (b : PP) (Y' : Matrix (Fin 16) ι PP), b ≠ 0 ∧ algebraMap PP K b • Y = Y'.map (algebraMap PP K) := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors PP) fun p : Fin 16 × ι => Y p.1 p.2
  choose f hf using hb
  refine ⟨b, Matrix.of fun a i => f (a, i), nonZeroDivisors.ne_zero b.2, ?_⟩
  ext a i
  rw [Matrix.map_apply, Matrix.of_apply, hf (a, i), Matrix.smul_apply, smul_eq_mul]
  exact (Algebra.smul_def _ _).symm

/-- An orthogonal projection on R^16 factors through its rank. -/
lemma half_proj {Q : Matrix (Fin 16) (Fin 16) ℝ} {n : ℕ} (h1 : Q.transpose = Q) (h2 : Q * Q = Q) (h3 : Q.trace = n) :
    ∃ c : Matrix (Fin n) (Fin 16) ℝ, ∀ z, c.mulVec (Q.mulVec z) ⬝ᵥ c.mulVec (Q.mulVec z) = Q.mulVec z ⬝ᵥ z := by
  refine half h1 ?_ fun z => ?_
  · have := rank_proj h1 h2
    rw [h3] at this
    exact_mod_cast this
  · have : Q *ᵥ z ⬝ᵥ z = Q *ᵥ z ⬝ᵥ Q *ᵥ z := by
      conv_lhs => rw [← h2, ← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h1]
    rw [this]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
end
end KG

namespace KG
open Matrix

section
variable {K : Type} [Field K] [CharZero K] [Algebra PP K] [IsFractionRing PP K]

omit [Algebra PP K] [IsFractionRing PP K] in
/-- The absolute value of a diagonal form, once its negative part is split off by explicit vectors. -/
lemma absf {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix (Fin 16) (Fin 16) K} (hA : A.transpose = A)
    {M : Matrix (Fin 16) ι K} {D : ι → K} (h : A = M * diagonal D * M.transpose) (J : Finset ι) (h0 : ∀ i ∈ J, D i = -1) (h1 : ∀ i ∉ J, D i = 1)
    (e : ι → Fin 16 → K) (he : ∀ i ∈ J, A.mulVec (e i) ⬝ᵥ e i = -1) (ho : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → A.mulVec (e i) ⬝ᵥ e j = 0) :
    ∃ Z : Matrix (Fin 16) ι K, Z * Z.transpose = A + (2 : K) • ∑ i ∈ J, vecMulVec (A.mulVec (e i)) (A.mulVec (e i)) := by
  obtain ⟨N, hN⟩ := peels A hA M D (fun i => by
    by_cases hi : i ∈ J
    · rw [h0 i hi]; ring
    · rw [h1 i hi]; ring) h e J h0 he ho
  refine ⟨Matrix.of fun a i => if i ∈ J then A.mulVec (e i) a else N a i, ?_⟩
  rw [two_smul, ← add_assoc, hN]
  ext a b
  have k : (N * diagonal (fun i => if i ∈ J then 0 else D i) * N.transpose) a b = ∑ i, if i ∈ J then 0 else N a i * N b i := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, transpose_apply]
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, h1 i hi]
  rw [Matrix.add_apply, k, Matrix.sum_apply, Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ J), add_comm]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ J <;> simp [hi]
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi, vecMulVec_apply]

lemma ext_mat {a b : Type} {X Y : Matrix a b PP} (h : ∀ (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 → X.map (MvPolynomial.eval (r • v)) = Y.map (MvPolynomial.eval (r • v))) : X = Y := by
  ext1 i j
  exact ext_unit fun r v hv => congrFun (congrFun (h r v hv) i) j

lemma ev_smul {a b : Type} (x : PP) (X : Matrix a b PP) (u : Fin 16 → ℝ) : (x • X).map (MvPolynomial.eval u) = (MvPolynomial.eval u x) • X.map (MvPolynomial.eval u) := smap _ x X

lemma ev_sum {τ : Finset ℝ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ} {F : ℝ → Matrix (Fin 16) (Fin 16) PP} {κ : ℝ → ℝ} {c : ℕ}
    (k0 : ∀ s ∈ τ, κ s ≠ 0) (hF : ∀ s ∈ τ, ∀ (r : ℝ) v, v ⬝ᵥ v = 1 → (F s).map (MvPolynomial.eval (r • v)) = ((r * r) ^ c * κ s) • E s v) (f : ℝ → ℝ)
    (r : ℝ) (v : Fin 16 → ℝ) (hv : v ⬝ᵥ v = 1) :
    (∑ s ∈ τ, (MvPolynomial.C (f s * (κ s)⁻¹) : PP) • F s).map (MvPolynomial.eval (r • v)) = (r * r) ^ c • ∑ s ∈ τ, f s • E s v := by
  have : (∑ s ∈ τ, (MvPolynomial.C (f s * (κ s)⁻¹) : PP) • F s).map (MvPolynomial.eval (r • v)) = ∑ s ∈ τ, ((MvPolynomial.C (f s * (κ s)⁻¹) : PP) • F s).map (MvPolynomial.eval (r • v)) := by
    ext a b; simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
  rw [this, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [ev_smul, hF s hs r v hv, MvPolynomial.eval_C, smul_smul, smul_smul]
  congr 1
  have := k0 s hs
  field_simp

/-- The polynomial relations of a factor of one projection. -/
lemma fac_rel {n : ℕ} {A : Matrix (Fin 16) (Fin 16) PP} {C : Matrix (Fin 16) (Fin n) PP} {d : ℕ} {x : PP}
    (h1 : C.transpose * C = q16 ^ (2 * d + 1) • (1 : Matrix (Fin n) (Fin n) PP)) (h2 : A * (C * C.transpose) = x • (C * C.transpose)) : A * C = x • C := by
  have : A * (C * C.transpose) * C = x • (C * C.transpose) * C := by rw [h2]
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one] at this
  ext1 a j
  have h := congrFun (congrFun this a) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  exact mul_left_cancel₀ (pow_ne_zero (2 * d + 1) q16_ne) (by linear_combination h)

lemma fac_orth {n p : ℕ} {C : Matrix (Fin 16) (Fin n) PP} {C' : Matrix (Fin 16) (Fin p) PP} {d d' : ℕ}
    (h1 : C.transpose * C = q16 ^ (2 * d + 1) • (1 : Matrix (Fin n) (Fin n) PP)) (h2 : C'.transpose * C' = q16 ^ (2 * d' + 1) • (1 : Matrix (Fin p) (Fin p) PP))
    (h : (C * C.transpose) * (C' * C'.transpose) = 0) : C.transpose * C' = 0 := by
  have : (C.transpose * C) * (C.transpose * C') * (C'.transpose * C') = 0 := by
    have := congrArg (fun X => C.transpose * X * C') h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at this
    rw [← this]; simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at this
  ext1 a j
  have h := congrFun (congrFun this a) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h ⊢
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (pow_ne_zero _ q16_ne))).resolve_left (pow_ne_zero _ q16_ne)

/-- Read the factor form off after division by the squared norm. -/
theorem assemble {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ 8) {S P : Matrix (Fin 16) (Fin 16) PP} {c : ℕ}
    (Z : Matrix (Fin 16) ι K)
    (h : (algebraMap PP K q16) • ((S.map (algebraMap PP K) * Z) * (S.map (algebraMap PP K) * Z).transpose) =
      (algebraMap PP K (q16 ^ c * q16 ^ c)) • P.map (algebraMap PP K)) :
    ∃ (G : Matrix (Fin 16) (Fin 16) PP) (y : PP) (Z' : Matrix (Fin 16) ι PP), P = q16 • G ∧ y ≠ 0 ∧ (y * y) • G = Z' * Z'.transpose := by
  obtain ⟨b, Y, hb, hY⟩ := clear_den (S.map (algebraMap PP K) * Z)
  obtain ⟨k, y, hy, hy0⟩ := split_pow _ (b * q16 ^ c) le_rfl (mul_ne_zero hb (pow_ne_zero _ q16_ne))
  obtain ⟨G, Z', h1, h2⟩ := divP hι k y Y hy0 (A := P) (by
    rw [← hy]
    ext1 i j
    refine IsFractionRing.injective PP K ?_
    have e1 := congrFun (congrFun h i) j
    have e2 := congrFun (congrFun (congrArg (fun X : Matrix (Fin 16) ι K => X * X.transpose) hY) i) j
    have e3 : ((Y.map (algebraMap PP K)) * (Y.map (algebraMap PP K)).transpose) i j = algebraMap PP K ((Y * Y.transpose) i j) := by
      simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, transpose_apply]
    replace e2 := e2.trans e3
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_mul] at e1 e2 ⊢
    rw [← e2]
    linear_combination (-(algebraMap PP K b * algebraMap PP K b)) * e1)
  exact ⟨G, y, Z', h1, fun h => hy0 (by rw [h, map_zero]), h2⟩
end
end KG

namespace KG
open Matrix

section
variable {K : Type} [Field K] [CharZero K] [Algebra PP K] [IsFractionRing PP K]

/-- A polynomial factor of one spectral projection. -/
private def Fac (Q : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ) (n d : ℕ) (C : Matrix (Fin 16) (Fin n) PP) : Prop :=
  ∀ (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 → (C.map (MvPolynomial.eval (r • v))) * (C.map (MvPolynomial.eval (r • v))).transpose = ((r * r) ^ (2 * d + 1)) • Q v ∧
    (C.map (MvPolynomial.eval (r • v))).transpose * (C.map (MvPolynomial.eval (r • v))) = ((r * r) ^ (2 * d + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Rows that diagonalize a combination of orthogonal projections. -/
lemma rows {τ : Finset ℝ} {E : ℝ → Matrix (Fin 16) (Fin 16) ℝ} (hP : Pr τ E) {μ : ℝ → ℝ} (h0 : ∀ s ∈ τ, μ s ≠ 0) {m : ℝ → ℕ} (hm : ∀ s ∈ τ, (E s).trace = m s) :
    ∃ C : Matrix (Σ s : τ, Fin (m s.1)) (Fin 16) ℝ, ∀ z, ∑ i, (if μ i.1.1 < 0 then (-1 : ℝ) else 1) * (C.mulVec ((∑ s ∈ τ, μ s • E s).mulVec z) i * C.mulVec ((∑ s ∈ τ, μ s • E s).mulVec z) i) =
      (∑ s ∈ τ, μ s • E s).mulVec z ⬝ᵥ z := by
  have hc : ∀ s : τ, ∃ c : Matrix (Fin (m s.1)) (Fin 16) ℝ, ∀ z, c.mulVec ((E s.1).mulVec z) ⬝ᵥ c.mulVec ((E s.1).mulVec z) = (E s.1).mulVec z ⬝ᵥ z :=
    fun s => half_proj (hP.s _ s.2) (hP.i _ s.2) (hm _ s.2)
  choose c hc using hc
  refine ⟨Matrix.of fun i a => (√|μ i.1.1|)⁻¹ * (c i.1 * E i.1.1) i.2 a, fun z => ?_⟩
  have e1 : ∀ i : (Σ s : τ, Fin (m s.1)), (Matrix.of fun (i : Σ s : τ, Fin (m s.1)) a => (√|μ i.1.1|)⁻¹ * (c i.1 * E i.1.1) i.2 a).mulVec ((∑ s ∈ τ, μ s • E s).mulVec z) i =
      (√|μ i.1.1|)⁻¹ * (μ i.1.1 * (c i.1).mulVec ((E i.1.1).mulVec z) i.2) := by
    intro i
    have : (c i.1 * E i.1.1).mulVec ((∑ s ∈ τ, μ s • E s).mulVec z) i.2 = μ i.1.1 * (c i.1).mulVec ((E i.1.1).mulVec z) i.2 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hP.mulL μ i.1.2, Matrix.mul_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
    rw [← this]
    simp only [mulVec, dotProduct, of_apply, Finset.mul_sum, mul_assoc]
  simp only [e1]
  rw [Fintype.sum_sigma, Matrix.sum_mulVec, sum_dotProduct, ← Finset.sum_coe_sort τ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.smul_mulVec, smul_dotProduct, ← hc s z, smul_eq_mul, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have k0 := h0 s.1 s.2
  have k1 : (√|μ s.1|)⁻¹ * (√|μ s.1|)⁻¹ = |μ s.1|⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg _)]
  have k2 : (if μ s.1 < 0 then (-1 : ℝ) else 1) * |μ s.1|⁻¹ * (μ s.1 * μ s.1) = μ s.1 := by
    by_cases h : μ s.1 < 0
    · rw [if_pos h, abs_of_neg h]; field_simp
    · rw [if_neg h, abs_of_nonneg (not_lt.1 h)]; field_simp
  linear_combination ((if μ s.1 < 0 then (-1 : ℝ) else 1) * (μ s.1 * μ s.1) * ((c s).mulVec ((E s.1).mulVec z) j * (c s).mulVec ((E s.1).mulVec z) j)) * k1 + ((c s).mulVec ((E s.1).mulVec z) j * (c s).mulVec ((E s.1).mulVec z) j) * k2

/-- The absolute value of the shifted Jacobi operator is a sum of squares of rational functions. -/
theorem absT {τ : Finset ℝ} {μ : ℝ → ℝ} {m : ℝ → ℕ} {A : Matrix (Fin 16) (Fin 16) PP} (hAt : A.transpose = A)
    {δ : PP} (hδ : δ ≠ 0) {N : Matrix (Fin 16) (Σ s : τ, Fin (m s.1)) PP}
    (hN : (δ * δ) • A = N * (diagonal (fun i => MvPolynomial.C (if μ i.1.1 < 0 then (-1 : ℝ) else 1)) : Matrix (Σ s : τ, Fin (m s.1)) (Σ s : τ, Fin (m s.1)) (MvPolynomial (Fin 16) ℝ)) * N.transpose)
    (d : ℝ → ℕ) (C : ∀ s, Matrix (Fin 16) (Fin (m s)) PP)
    (g1 : ∀ s ∈ τ, μ s < 0 → (C s).transpose * C s = q16 ^ (2 * d s + 1) • (1 : Matrix (Fin (m s)) (Fin (m s)) PP))
    (g2 : ∀ s ∈ τ, μ s < 0 → A * C s = (MvPolynomial.C (μ s) * q16) • C s)
    (g3 : ∀ s ∈ τ, μ s < 0 → ∀ t ∈ τ, μ t < 0 → s ≠ t → (C s).transpose * C t = 0)
    {F : ℝ → Matrix (Fin 16) (Fin 16) PP} {c : ℕ} (g4 : ∀ s ∈ τ, μ s < 0 → q16 ^ c • (C s * (C s).transpose) = q16 ^ (2 * d s + 1) • F s) :
    ∃ Z : Matrix (Fin 16) (Σ s : τ, Fin (m s.1)) K, (algebraMap PP K (q16 ^ c)) • (Z * Z.transpose) =
      (algebraMap PP K (q16 ^ c)) • A.map (algebraMap PP K) +
      (algebraMap PP K (2 * q16)) • (∑ s ∈ τ, (MvPolynomial.C (if μ s < 0 then |μ s| else 0) : PP) • F s).map (algebraMap PP K) := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = algebraMap PP K := ⟨_, rfl⟩
  have inj : Function.Injective φ := by rw [hφ]; exact IsFractionRing.injective PP K
  rw [← hφ]
  have nz : ∀ {x : PP}, x ≠ 0 → φ x ≠ 0 := fun hx h => hx (inj (by rw [h, map_zero]))
  have q0 := nz q16_ne
  let ψ : ℝ → K := fun r => φ (MvPolynomial.C r)
  have ψm : ∀ a b, ψ (a * b) = ψ a * ψ b := fun a b => by show φ _ = φ _ * φ _; rw [← map_mul, ← map_mul]
  let e : (Σ s : τ, Fin (m s.1)) → Fin 16 → K := fun i a => ψ (√|μ i.1.1|)⁻¹ * (φ q16 ^ (d i.1.1 + 1))⁻¹ * φ (C i.1.1 a i.2)
  have A1 : ∀ i : (Σ s : τ, Fin (m s.1)), μ i.1.1 < 0 → (A.map φ).mulVec (e i) = (ψ (μ i.1.1) * φ q16) • e i := by
    intro i hi
    funext a
    have := congrArg φ (congrFun (congrFun (g2 _ i.1.2 hi) a) i.2)
    rw [Matrix.mul_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul] at this
    rw [Pi.smul_apply, smul_eq_mul]
    show ∑ b, φ (A a b) * (ψ (√|μ i.1.1|)⁻¹ * (φ q16 ^ (d i.1.1 + 1))⁻¹ * φ (C i.1.1 b i.2)) = ψ (μ i.1.1) * φ q16 * (ψ (√|μ i.1.1|)⁻¹ * (φ q16 ^ (d i.1.1 + 1))⁻¹ * φ (C i.1.1 a i.2))
    have h2 : ∑ b, φ (A a b) * (ψ (√|μ i.1.1|)⁻¹ * (φ q16 ^ (d i.1.1 + 1))⁻¹ * φ (C i.1.1 b i.2)) = (ψ (√|μ i.1.1|)⁻¹ * (φ q16 ^ (d i.1.1 + 1))⁻¹) * ∑ b, φ (A a b * C i.1.1 b i.2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_mul]; ring
    rw [h2, this]
    show _ * (ψ (μ i.1.1) * φ q16 * _) = _
    ring
  have sq : ∀ s, μ s < 0 → ψ (√|μ s|)⁻¹ * ψ (√|μ s|)⁻¹ * ψ (μ s) = -1 := by
    intro s hs
    rw [← ψm, ← ψm, ← mul_inv, Real.mul_self_sqrt (abs_nonneg _), abs_of_neg hs]
    have : (-μ s)⁻¹ * μ s = -1 := by field_simp [hs.ne]
    rw [this]; show φ (MvPolynomial.C (-1)) = -1
    rw [map_neg, map_neg, map_one, map_one]
  have dot : ∀ i j : (Σ s : τ, Fin (m s.1)), e i ⬝ᵥ e j = ψ (√|μ i.1.1|)⁻¹ * (φ q16 ^ (d i.1.1 + 1))⁻¹ * (ψ (√|μ j.1.1|)⁻¹ * (φ q16 ^ (d j.1.1 + 1))⁻¹) * φ (((C i.1.1).transpose * C j.1.1) i.2 j.2) := by
    intro i j
    rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, transpose_apply]
    show ψ (√|μ i.1.1|)⁻¹ * (φ q16 ^ (d i.1.1 + 1))⁻¹ * φ (C i.1.1 a i.2) * (ψ (√|μ j.1.1|)⁻¹ * (φ q16 ^ (d j.1.1 + 1))⁻¹ * φ (C j.1.1 a j.2)) = _
    ring
  have hM : A.map φ = ((φ δ)⁻¹ • N.map φ) * diagonal (fun i : (Σ s : τ, Fin (m s.1)) => if μ i.1.1 < 0 then (-1 : K) else 1) * ((φ δ)⁻¹ • N.map φ).transpose := by
    ext a b
    have h1 := congrArg φ (congrFun (congrFun hN a) b)
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, Matrix.mul_apply, map_sum] at h1
    rw [Matrix.mul_apply, Matrix.map_apply]
    have h2 : ∀ i, (((φ δ)⁻¹ • N.map φ) * diagonal (fun i : (Σ s : τ, Fin (m s.1)) => if μ i.1.1 < 0 then (-1 : K) else 1)) a i * ((φ δ)⁻¹ • N.map φ).transpose i b =
        (φ δ)⁻¹ * (φ δ)⁻¹ * φ ((N * (diagonal (fun i => MvPolynomial.C (if μ i.1.1 < 0 then (-1 : ℝ) else 1)) : Matrix (Σ s : τ, Fin (m s.1)) (Σ s : τ, Fin (m s.1)) (MvPolynomial (Fin 16) ℝ))) a i * N.transpose i b) := by
      intro i
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, transpose_apply, transpose_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.map_apply, Matrix.map_apply, map_mul, map_mul]
      have : φ (MvPolynomial.C (if μ i.1.1 < 0 then (-1 : ℝ) else 1)) = if μ i.1.1 < 0 then (-1 : K) else 1 := by
        by_cases h : μ i.1.1 < 0
        · rw [if_pos h, if_pos h, map_neg, map_neg, map_one, map_one]
        · rw [if_neg h, if_neg h, map_one, map_one]
      rw [this]; ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, ← h1]
    have := nz hδ
    field_simp
  obtain ⟨Z, hZ⟩ := absf (A := A.map φ) (by rw [← transpose_map, hAt]) hM (Finset.univ.filter fun i => μ i.1.1 < 0) (fun i hi => if_pos (Finset.mem_filter.1 hi).2)
    (fun i hi => if_neg fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) e (fun i hi => by
      have hi := (Finset.mem_filter.1 hi).2
      rw [A1 i hi, smul_dotProduct, dot, g1 _ i.1.2 hi, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one, map_pow]
      have := sq _ hi
      have k : (φ q16 ^ (d i.1.1 + 1))⁻¹ * (φ q16 ^ (d i.1.1 + 1))⁻¹ * (φ q16 * φ q16 ^ (2 * d i.1.1 + 1)) = 1 := by
        rw [← pow_succ', ← mul_inv, ← pow_add, show d i.1.1 + 1 + (d i.1.1 + 1) = 2 * d i.1.1 + 1 + 1 by ring]
        exact inv_mul_cancel₀ (pow_ne_zero _ q0)
      linear_combination (ψ (√|μ i.1.1|)⁻¹ * ψ (√|μ i.1.1|)⁻¹ * ψ (μ i.1.1)) * k + this)
    (fun i hi j hj hij => by
      have hi := (Finset.mem_filter.1 hi).2
      have hj := (Finset.mem_filter.1 hj).2
      rw [A1 i hi, smul_dotProduct, dot]
      have : ((C i.1.1).transpose * C j.1.1) i.2 j.2 = 0 := by
        obtain ⟨⟨s, hs⟩, a⟩ := i
        obtain ⟨⟨t, ht⟩, b⟩ := j
        by_cases hst : s = t
        · subst hst
          have hab : a ≠ b := fun h => hij (by rw [h])
          rw [g1 _ hs hi, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero]
        · rw [g3 _ hs hi _ ht hj hst, Matrix.zero_apply]
      rw [this, map_zero, mul_zero, smul_zero])
  refine ⟨Z, ?_⟩
  rw [hZ, smul_add, smul_smul, mul_comm _ (2 : K), map_mul φ 2 q16, map_ofNat, ← smul_smul, ← smul_smul (2 : K)]
  congr 2
  ext a b
  rw [Matrix.smul_apply, Matrix.sum_apply, Finset.sum_filter, Fintype.sum_sigma, Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply, map_sum, ← Finset.sum_coe_sort τ, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : μ s.1 < 0
  · simp only [hs, if_true]
    have h4 := congrArg φ (congrFun (congrFun (g4 _ s.2 hs) a) b)
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Matrix.mul_apply, map_sum, map_pow, map_pow] at h4
    have h5 : ∀ j : Fin (m s.1), vecMulVec ((A.map φ).mulVec (e ⟨s, j⟩)) ((A.map φ).mulVec (e ⟨s, j⟩)) a b =
        (ψ (√|μ s.1|)⁻¹ * ψ (√|μ s.1|)⁻¹ * ψ (μ s.1)) * ψ (μ s.1) * (φ q16 * φ q16 * ((φ q16 ^ (d s.1 + 1))⁻¹ * (φ q16 ^ (d s.1 + 1))⁻¹)) * φ (C s.1 a j * (C s.1).transpose j b) := by
      intro j
      rw [A1 ⟨s, j⟩ hs, vecMulVec_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, transpose_apply]
      show ψ (μ s.1) * φ q16 * (ψ (√|μ s.1|)⁻¹ * (φ q16 ^ (d s.1 + 1))⁻¹ * φ (C s.1 a j)) * (ψ (μ s.1) * φ q16 * (ψ (√|μ s.1|)⁻¹ * (φ q16 ^ (d s.1 + 1))⁻¹ * φ (C s.1 b j))) = _
      ring
    rw [Finset.sum_congr rfl fun j _ => h5 j, ← Finset.mul_sum, sq _ hs, Matrix.smul_apply, smul_eq_mul, map_mul φ]
    have h6 : φ (MvPolynomial.C |μ s.1|) = -ψ (μ s.1) := by
      rw [abs_of_neg hs, map_neg, map_neg]
    have k : (φ q16 ^ (d s.1 + 1))⁻¹ * (φ q16 ^ (d s.1 + 1))⁻¹ * (φ q16 * φ q16 ^ (2 * d s.1 + 1)) = 1 := by
      rw [← pow_succ', ← mul_inv, ← pow_add, show d s.1 + 1 + (d s.1 + 1) = 2 * d s.1 + 1 + 1 by ring]
      exact inv_mul_cancel₀ (pow_ne_zero _ q0)
    rw [h6, map_pow]
    linear_combination (-ψ (μ s.1) * (φ q16 * φ q16 * ((φ q16 ^ (d s.1 + 1))⁻¹ * (φ q16 ^ (d s.1 + 1))⁻¹))) * h4 - (ψ (μ s.1) * φ q16 * φ (F s.1 a b)) * k
  · simp [hs]
end
end KG

namespace KG
open Matrix

section
variable {K : Type} [Field K] [CharZero K] [Algebra PP K] [IsFractionRing PP K]

lemma ev_sum' {τ : Finset ℝ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ} {F : ℝ → Matrix (Fin 16) (Fin 16) PP} {c : ℕ}
    (hF : ∀ s ∈ τ, ∀ (r : ℝ) v, v ⬝ᵥ v = 1 → (F s).map (MvPolynomial.eval (r • v)) = (r * r) ^ c • E s v) (f : ℝ → ℝ)
    (r : ℝ) (v : Fin 16 → ℝ) (hv : v ⬝ᵥ v = 1) :
    (∑ s ∈ τ, (MvPolynomial.C (f s) : PP) • F s).map (MvPolynomial.eval (r • v)) = (r * r) ^ c • ∑ s ∈ τ, f s • E s v := by
  have : (∑ s ∈ τ, (MvPolynomial.C (f s) : PP) • F s).map (MvPolynomial.eval (r • v)) = ∑ s ∈ τ, ((MvPolynomial.C (f s) : PP) • F s).map (MvPolynomial.eval (r • v)) := by
    ext a b; simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
  rw [this, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [ev_smul, hF s hs r v hv, MvPolynomial.eval_C, smul_smul, smul_smul, mul_comm]

/-- The polynomial form of the relations between the shifted operator, its absolute value and its square. -/
lemma identity {τ : Finset ℝ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ} (hP : ∀ v, v ⬝ᵥ v = 1 → Pr τ fun t => E t v)
    {μ : ℝ → ℝ} {A : Matrix (Fin 16) (Fin 16) PP} (hA : ∀ (r : ℝ) v, v ⬝ᵥ v = 1 → A.map (MvPolynomial.eval (r • v)) = (r * r) • ∑ s ∈ τ, μ s • E s v)
    {F : ℝ → Matrix (Fin 16) (Fin 16) PP} {n : ℕ} (hF : ∀ s ∈ τ, ∀ (r : ℝ) v, v ⬝ᵥ v = 1 → (F s).map (MvPolynomial.eval (r • v)) = (r * r) ^ (n + 1) • E s v)
    {η : ℝ} (hη : ∀ s ∈ τ, 0 < μ s * (μ s - η)) :
    ∃ S : Matrix (Fin 16) (Fin 16) PP, S.transpose = S ∧ q16 ^ (n + 1) • (S * A * S) + (2 * q16) • (S * (∑ s ∈ τ, (MvPolynomial.C (if μ s < 0 then |μ s| else 0) : PP) • F s) * S) =
      q16 ^ (2 * (n + 1) + n) • (A * A - (MvPolynomial.C η * q16) • A) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun s => √(μ s * (μ s - η) * |μ s|⁻¹) := ⟨_, rfl⟩
  refine ⟨∑ s ∈ τ, (MvPolynomial.C (f s) : PP) • F s, ?_, ?_⟩
  · refine ext_mat fun r v hv => ?_
    rw [transpose_map, ev_sum' hF f r v hv, transpose_smul, (hP v hv).tr f]
  · refine ext_mat fun r v hv => ?_
    have m2 : MvPolynomial.eval (r • v) (2 * q16) = 2 * (r * r) := by rw [map_mul, eval_q r hv, map_ofNat]
    have ma : ∀ X Y : Matrix (Fin 16) (Fin 16) PP, (X + Y).map (MvPolynomial.eval (r • v)) = X.map (MvPolynomial.eval (r • v)) + Y.map (MvPolynomial.eval (r • v)) := fun X Y => by
      ext a b; simp
    have ms : ∀ X Y : Matrix (Fin 16) (Fin 16) PP, (X - Y).map (MvPolynomial.eval (r • v)) = X.map (MvPolynomial.eval (r • v)) - Y.map (MvPolynomial.eval (r • v)) := fun X Y => by
      ext a b; simp
    rw [ma, ev_smul, ev_smul, ev_smul, ms, ev_smul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ev_sum' hF f r v hv, ev_sum' hF _ r v hv, hA r v hv, m2, map_pow, map_pow, map_mul, MvPolynomial.eval_C, eval_q r hv]
    have p := hP v hv
    simp only [Matrix.smul_mul, Matrix.mul_smul, p.mul, smul_smul, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← add_smul, ← sub_smul, smul_smul]
    congr 1
    have k : f s * f s = μ s * (μ s - η) * |μ s|⁻¹ := by
      rw [hf]; exact Real.mul_self_sqrt (mul_nonneg (hη s hs).le (inv_nonneg.2 (abs_nonneg _)))
    have k0 : μ s ≠ 0 := fun h => by have := hη s hs; rw [h, zero_mul] at this; exact lt_irrefl _ this
    have k2 : f s * f s * (μ s + 2 * (if μ s < 0 then |μ s| else 0)) = μ s * (μ s - η) := by
      rw [k]
      by_cases h : μ s < 0
      · rw [if_pos h, abs_of_neg h]; field_simp; ring
      · rw [if_neg h, abs_of_nonneg (not_lt.1 h)]; field_simp; ring
    have e1 : (r * r) ^ (2 * (n + 1) + n) * (r * r) * (r * r) = (r * r) ^ (n + 1) * (r * r) ^ (n + 1) * (r * r) ^ (n + 1) * (r * r) := by ring
    linear_combination ((r * r) ^ (n + 1) * (r * r) ^ (n + 1) * (r * r) ^ (n + 1) * (r * r)) * k2

/-- The value of a quotient by the squared norm, also at the origin. -/
lemma quot_eval {G P : Matrix (Fin 16) (Fin 16) PP} (h : P = q16 • G) {v : Fin 16 → ℝ} (hv : v ⬝ᵥ v = 1) {Q : Matrix (Fin 16) (Fin 16) ℝ}
    (hP : ∀ r : ℝ, P.map (MvPolynomial.eval (r • v)) = ((r * r) * (r * r)) • Q) (r : ℝ) : G.map (MvPolynomial.eval (r • v)) = (r * r) • Q := by
  ext a b
  have h1 : Continuous fun r : ℝ => MvPolynomial.eval (r • v) (G a b) := (MvPolynomial.continuous_eval (G a b)).comp (continuous_id.smul continuous_const)
  have h2 : Continuous fun r : ℝ => (r * r) * Q a b := by fun_prop
  refine congrFun (h1.ext_on (dense_compl_singleton (0 : ℝ)) h2 fun r hr => ?_) r
  have hr0 : r ≠ 0 := hr
  have := congrFun (congrFun (hP r) a) b
  rw [h, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, eval_q r hv] at this
  exact mul_left_cancel₀ (mul_ne_zero hr0 hr0) (by linear_combination this)

/-- Pass from the absolute value to the divided square. -/
lemma pass {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ 8) {S A W P : Matrix (Fin 16) (Fin 16) PP} {n : ℕ} (hS : S.transpose = S)
    (h : q16 ^ (n + 1) • (S * A * S) + (2 * q16) • (S * W * S) = q16 ^ (2 * (n + 1) + n) • P) {Z : Matrix (Fin 16) ι K}
    (hZ : (algebraMap PP K (q16 ^ (n + 1))) • (Z * Z.transpose) =
      (algebraMap PP K (q16 ^ (n + 1))) • A.map (algebraMap PP K) + (algebraMap PP K (2 * q16)) • W.map (algebraMap PP K)) :
    ∃ (G : Matrix (Fin 16) (Fin 16) PP) (y : PP) (Z' : Matrix (Fin 16) ι PP), P = q16 • G ∧ y ≠ 0 ∧ (y * y) • G = Z' * Z'.transpose := by
  refine assemble hι (S := S) (c := n + 1) Z ?_
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = algebraMap PP K := ⟨_, rfl⟩
  have inj : Function.Injective φ := by rw [hφ]; exact IsFractionRing.injective PP K
  rw [← hφ] at hZ ⊢
  have q0 : φ q16 ≠ 0 := fun h => q16_ne (inj (by rw [h, map_zero]))
  have e1 : φ (q16 ^ (n + 1)) • ((S.map φ * Z) * (S.map φ * Z).transpose) = φ (q16 ^ (2 * (n + 1) + n)) • P.map φ := by
    have a1 : (S.map φ).transpose = S.map φ := by rw [← transpose_map, hS]
    have a2 : φ (q16 ^ (n + 1)) • ((S.map φ * Z) * (S.map φ * Z).transpose) = S.map φ * (φ (q16 ^ (n + 1)) • (Z * Z.transpose)) * S.map φ := by
      rw [transpose_mul, a1, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    rw [a2, hZ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    have a3 := congrArg (fun X : Matrix (Fin 16) (Fin 16) PP => X.map φ) h
    have mm : ∀ X Y : Matrix (Fin 16) (Fin 16) PP, (X * Y).map φ = X.map φ * Y.map φ := fun X Y => Matrix.map_mul
    have ma : ∀ X Y : Matrix (Fin 16) (Fin 16) PP, (X + Y).map φ = X.map φ + Y.map φ := fun X Y => by
      ext a b; simp only [Matrix.map_apply, Matrix.add_apply, map_add]
    simp only [ma, smap, mm] at a3
    exact a3
  ext a b
  have := congrFun (congrFun e1 a) b
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow] at this ⊢
  refine mul_left_cancel₀ (pow_ne_zero (n + 1) q0) ?_
  have e : φ q16 ^ (2 * (n + 1) + n) * φ q16 = φ q16 ^ (n + 1) * (φ q16 ^ (n + 1) * φ q16 ^ (n + 1)) := by ring
  linear_combination (φ q16) * this + ((P.map φ) a b) * e
end
end KG

namespace KG
open Matrix

/-- The case in which every eigenvalue on one side of the large one has a polynomial factor. -/
theorem middle {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : Spec R σ m E) {α : ℝ} (hα : α ∈ σ) (h7 : 7 ≤ m α) (hm1 : ∀ t ∈ σ, 1 ≤ m t) (ε : ℝ) (hε : ε ≠ 0)
    (fac : ∀ s ∈ σ.erase α, ε * (s - α) < 0 → ∃ (d : ℕ) (C : Matrix (Fin 16) (Fin (m s)) PP), Fac (E s) (m s) d C)
    {t : ℝ} (ht : t ∈ σ.erase α) (a b : Fin 16) : q16 ^ (σ.erase α).card ∣ J.polyFilter R (σ.erase t).toList a b := by
  classical
  obtain ⟨T, hs, hy, hp, hT⟩ := setup hR h hα ε
  have hP := h.pr (Finset.erase_subset α σ)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → ℝ, μ = fun s => ε * (s - α) := ⟨_, rfl⟩
  have h0 : ∀ s ∈ σ.erase α, μ s ≠ 0 := fun s hs => by
    rw [hμ]; exact mul_ne_zero hε (sub_ne_zero.2 (Finset.ne_of_mem_erase hs))
  have hinj : ∀ s ∈ σ.erase α, ∀ t ∈ σ.erase α, s ≠ t → μ s ≠ μ t := fun s _ t _ hst he => by
    rw [hμ] at he; exact hst (by have := mul_left_cancel₀ hε he; linarith)
  replace hT : ∀ u, u ⬝ᵥ u = 1 → T u u = ∑ s ∈ σ.erase α, μ s • E s u := by rw [hμ]; exact hT
  replace fac : ∀ s, ∃ (d : ℕ) (C : Matrix (Fin 16) (Fin (m s)) PP), s ∈ σ.erase α → μ s < 0 → Fac (E s) (m s) d C := fun s => by
    by_cases hc : s ∈ σ.erase α ∧ μ s < 0
    · obtain ⟨d, C, hC⟩ := fac s hc.1 (by have := hc.2; rwa [hμ] at this)
      exact ⟨d, C, fun _ _ => hC⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose d C hC using fac
  have hmt : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → ∀ s ∈ σ.erase α, (E s u).trace = m s := fun u hu s hs => ((h u hu).1 s (Finset.mem_of_mem_erase hs)).2.2.1
  obtain ⟨hr, G, g1, g2, g3⟩ := consts hP h0 hT hmt
  have hc := h.count
  rw [← Finset.add_sum_erase σ m hα] at hc
  have hge : 1 ≤ ∑ s ∈ σ.erase α, m s := (hm1 t (Finset.mem_of_mem_erase ht)).trans (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) ht)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hge
  rw [hn] at hr
  have he : (Pi.single 0 1 : Fin 16 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have hX : (Pi.single 0 1 : Fin 16 → ℝ) ≠ 0 := by
    intro h; rw [h] at he; simp at he
  have hcard : Fintype.card (Σ s : (σ.erase α : Finset ℝ), Fin (m s.1)) = n + 1 := by
    rw [Fintype.card_sigma, ← hn, ← Finset.sum_coe_sort (σ.erase α)]
    exact Finset.sum_congr rfl fun s _ => Fintype.card_fin _
  obtain ⟨C0, hC0⟩ := rows (hP _ he) h0 (hmt _ he)
  obtain ⟨δ, N, hδ, hN⟩ := factorD T hs hy hp G (m := n) (k := 15 - n) (by omega) (by omega) hr (g1 n (15 - n)) g2 g3
    hcard hX C0 (fun i => if μ i.1.1 < 0 then (-1 : ℝ) else 1) (fun i => by split_ifs <;> norm_num) (fun z => by rw [hT _ he]; exact hC0 z)
  have hA : ∀ (r : ℝ) v, v ⬝ᵥ v = 1 → (pA T).map (MvPolynomial.eval (r • v)) = (r * r) • ∑ s ∈ σ.erase α, μ s • E s v := fun r v hv => by
    rw [pA_eval, sc, hT v hv]
  have hAt : (pA T).transpose = pA T := ext_mat fun r v hv => by rw [transpose_map, hA r v hv, transpose_smul, (hP v hv).tr μ]
  obtain ⟨c, hcc⟩ : ∃ c, c = (σ.erase α).card := ⟨_, rfl⟩
  have hκ : ∀ s, ∃ κ : ℝ, s ∈ σ.erase α → κ ≠ 0 ∧ ∀ (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 →
      (J.polyFilter R (σ.erase s).toList).map (MvPolynomial.eval (r • v)) = ((r * r) ^ (c + 1) * κ) • E s v := fun s => by
    by_cases hs : s ∈ σ.erase α
    · obtain ⟨κ, k1, k2⟩ := J.ev_single hR.1 h (Finset.mem_of_mem_erase hs)
      have ec : (σ.erase s).card = c := by
        rw [hcc, Finset.card_erase_of_mem (Finset.mem_of_mem_erase hs), Finset.card_erase_of_mem hα]
      rw [ec] at k2
      exact ⟨κ, fun _ => ⟨k1, k2⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose κ hκ using hκ
  obtain ⟨F, hFd⟩ : ∃ F : ℝ → Matrix (Fin 16) (Fin 16) PP, F = fun s => (MvPolynomial.C (κ s)⁻¹ : PP) • J.polyFilter R (σ.erase s).toList := ⟨_, rfl⟩
  have hF : ∀ s ∈ σ.erase α, ∀ (r : ℝ) v, v ⬝ᵥ v = 1 → (F s).map (MvPolynomial.eval (r • v)) = (r * r) ^ (c + 1) • E s v := fun s hs r v hv => by
    rw [hFd]
    show ((MvPolynomial.C (κ s)⁻¹ : PP) • J.polyFilter R (σ.erase s).toList).map (MvPolynomial.eval (r • v)) = _
    rw [ev_smul, (hκ s hs).2 r v hv, MvPolynomial.eval_C, smul_smul]
    congr 1
    have := (hκ s hs).1
    field_simp
  have c1 : ∀ s ∈ σ.erase α, μ s < 0 → ∀ (r : ℝ) v, v ⬝ᵥ v = 1 → (C s * (C s).transpose).map (MvPolynomial.eval (r • v)) = (r * r) ^ (2 * d s + 1) • E s v := fun s hs hs0 r v hv => by
    rw [Matrix.map_mul, transpose_map]; exact (hC s hs hs0 r v hv).1
  have k1 : ∀ s ∈ σ.erase α, μ s < 0 → (C s).transpose * C s = q16 ^ (2 * d s + 1) • (1 : Matrix (Fin (m s)) (Fin (m s)) PP) := fun s hs hs0 => ext_mat fun r v hv => by
    rw [Matrix.map_mul, transpose_map, (hC s hs hs0 r v hv).2, ev_smul, map_pow, eval_q r hv, Matrix.map_one _ (map_zero _) (map_one _)]
  have k2 : ∀ s ∈ σ.erase α, μ s < 0 → pA T * C s = (MvPolynomial.C (μ s) * q16) • C s := fun s hs hs0 => fac_rel (k1 s hs hs0) (ext_mat fun r v hv => by
    rw [Matrix.map_mul, c1 s hs hs0 r v hv, ev_smul, c1 s hs hs0 r v hv, hA r v hv, Matrix.smul_mul, Matrix.mul_smul, (hP v hv).mulR μ hs, map_mul, MvPolynomial.eval_C, eval_q r hv, smul_smul, smul_smul, smul_smul]
    congr 1; ring)
  have k3 : ∀ s ∈ σ.erase α, μ s < 0 → ∀ t ∈ σ.erase α, μ t < 0 → s ≠ t → (C s).transpose * C t = 0 := fun s hs hs0 t ht ht0 hst => fac_orth (k1 s hs hs0) (k1 t ht ht0) (ext_mat fun r v hv => by
    rw [Matrix.map_mul, c1 s hs hs0 r v hv, c1 t ht ht0 r v hv, Matrix.smul_mul, Matrix.mul_smul, (hP v hv).o s hs t ht hst, smul_zero, smul_zero, Matrix.map_zero _ (map_zero _)])
  have k4 : ∀ s ∈ σ.erase α, μ s < 0 → q16 ^ (c + 1) • (C s * (C s).transpose) = q16 ^ (2 * d s + 1) • F s := fun s hs hs0 => ext_mat fun r v hv => by
    rw [ev_smul, ev_smul, c1 s hs hs0 r v hv, hF s hs r v hv, map_pow, map_pow, eval_q r hv, smul_smul, smul_smul, mul_comm]
  obtain ⟨Z, hZ⟩ := absT (K := FractionRing PP) hAt hδ hN d C k1 k2 k3 k4
  obtain ⟨η, n1, n2⟩ := eta _ μ h0 hinj
  obtain ⟨S, hS, hI⟩ := identity hP hA hF n1
  have h8 : Fintype.card (Σ s : (σ.erase α : Finset ℝ), Fin (m s.1)) ≤ 8 := by rw [hcard]; omega
  obtain ⟨Q, y, Z', q1, q2, q3⟩ := pass h8 hS hI hZ
  have hQ : ∀ (r : ℝ) v, v ⬝ᵥ v = 1 → Q.map (MvPolynomial.eval (r • v)) = (r * r) • ∑ s ∈ σ.erase α, (fun s => μ s * (μ s - η)) s • E s v := fun r v hv => by
    refine quot_eval q1 hv (fun r => ?_) r
    have ms : ∀ X Y : Matrix (Fin 16) (Fin 16) PP, (X - Y).map (MvPolynomial.eval (r • v)) = X.map (MvPolynomial.eval (r • v)) - Y.map (MvPolynomial.eval (r • v)) := fun X Y => by
      ext a b; simp
    rw [ms, ev_smul, Matrix.map_mul, hA r v hv, Matrix.smul_mul, Matrix.mul_smul, (hP v hv).mul, map_mul, MvPolynomial.eval_C, eval_q r hv]
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
    exact Finset.sum_congr rfl fun s _ => by congr 1; ring
  have := conclude hP hQ h8 q2 q3 (fun s hs => (n1 s hs).ne') n2 ht (F := J.polyFilter R (σ.erase t).toList) (κ := κ t) (by rw [← hcc]; exact (hκ t ht).2) a b
  exact this

/-- Divisibility of the filter makes the projection quadratic. -/
theorem toB {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (hR1 : ∀ i j k l, R i j k l = -R j i k l) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ)
    (hd : ∀ a b, q16 ^ (σ.erase t).card ∣ J.polyFilter R (σ.erase t).toList a b) :
    ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ,
      ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u := by
  obtain ⟨κ, k0, hκ⟩ := J.ev_single hR1 h ht
  choose H hH using hd
  have e : ∀ a b (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 → MvPolynomial.eval (r • v) (q16 * H a b) = r ^ 4 * (κ * E t v a b) := by
    intro a b r v hv
    by_cases hr : r = 0
    · subst hr; rw [map_mul, eval_q 0 hv]; ring
    have := congrFun (congrFun (hκ r v hv) a) b
    rw [Matrix.map_apply, hH, map_mul, map_pow, eval_q r hv, Matrix.smul_apply, smul_eq_mul] at this
    rw [map_mul, eval_q r hv]
    refine mul_left_cancel₀ (pow_ne_zero (σ.erase t).card (mul_ne_zero hr hr)) ?_
    linear_combination (r * r) * this
  have e4 : ∀ a b (r : ℝ) u, MvPolynomial.eval (r • u) (q16 * H a b) = r ^ 4 * MvPolynomial.eval u (q16 * H a b) := by
    intro a b r u
    obtain ⟨ρ, v, hv, rfl⟩ : ∃ (ρ : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 ∧ u = ρ • v := by
      by_cases hu : u = 0
      · exact ⟨0, Pi.single 0 1, by simp, by rw [hu, zero_smul]⟩
      · obtain ⟨ρ, v, -, hv, he⟩ := normalize hu; exact ⟨ρ, v, hv, he⟩
    rw [smul_smul, e a b _ v hv, e a b _ v hv]; ring
  choose B hB using fun a b => quartic (q16 * H a b) (H a b) rfl (e4 a b)
  refine ⟨fun i l j k => κ⁻¹ * B l i j k, fun u hu => ?_⟩
  have hu' : u ⬝ᵥ u = 1 := hu
  ext l i
  have h1 := e l i 1 u hu'
  rw [one_smul, hB, hu', one_mul, one_pow, one_mul] at h1
  rw [Matrix.of_apply]
  have h2 : ∑ j, ∑ k, u j * u k * (κ⁻¹ * B l i j k) = κ⁻¹ * ∑ j, ∑ k, u j * u k * B l i j k := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h2, h1]; field_simp
end KG

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 R σ m E hR h h4 hm hmid
  obtain ⟨α, hα, h7, ⟨β, hβ, hβα⟩, hγ⟩ := hmid
  have h' : KG.Spec R σ m E := h
  have hβe : β ∈ σ.erase α := Finset.mem_erase.2 ⟨hβα.ne, hβ⟩
  have small : ∀ s ∈ σ, m s < 3 → ∃ (d : ℕ) (C : Matrix (Fin 16) (Fin (m s)) (MvPolynomial (Fin 16) ℝ)), KG.Fac (E s) (m s) d C := by
    intro s hs hs3
    have key : ∀ n, m s = n → 1 ≤ n → n < 3 → ∃ (d : ℕ) (C : Matrix (Fin 16) (Fin n) (MvPolynomial (Fin 16) ℝ)), KG.Fac (E s) n d C := by
      intro n hn hn1 hn3
      obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      · exact h1 R σ m E hR h s hs hn
      · exact h2 R σ m E hR h s hs hn
    exact key (m s) rfl (hm s hs) hs3
  have go : ∀ ε : ℝ, ε ≠ 0 → (∀ s ∈ σ.erase α, ε * (s - α) < 0 → m s < 3) →
      ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ,
        ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u := by
    intro ε hε hs
    refine ⟨β, hβ, KG.toB hR.1 h' hβ fun a b => ?_⟩
    have := KG.middle hR h' hα h7 hm ε hε (fun s hs1 hs2 => small s (Finset.mem_of_mem_erase hs1) (hs s hs1 hs2)) hβe a b
    rwa [Finset.card_erase_of_mem hα, ← Finset.card_erase_of_mem hβ] at this
  by_cases hA : ∃ β ∈ σ, β < α ∧ 3 ≤ m β
  · by_cases hB : ∃ γ ∈ σ, α < γ ∧ 3 ≤ m γ
    · exact h3 R σ m E hR h h4 hm ⟨α, hα, h7, hA, hB⟩
    · refine go (-1) (by norm_num) fun s hs hl => ?_
      by_contra hc
      exact hB ⟨s, Finset.mem_of_mem_erase hs, by linarith, not_lt.1 hc⟩
  · refine go 1 one_ne_zero fun s hs hl => ?_
    by_contra hc
    exact hA ⟨s, Finset.mem_of_mem_erase hs, by linarith, not_lt.1 hc⟩

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
