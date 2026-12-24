import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-
Dimension 16, three tangent Jacobi eigenvalues, one of multiplicity seven or eight.

This file proves the case in which that eigenvalue is the smallest or the largest. The two
hypotheses are the remaining cases, in which it lies strictly between the other two.

Proof of the extreme case.
* Shift by the extreme eigenvalue and fix the sign. The Jacobi operator T(u,u) is then positive
  semidefinite of constant rank at most eight, with two positive eigenvalues.
* Fix X. Duality and the second order kernel expansion give a square matrix Q(u), linear in u, with
  Q(u)^T Q(u) = W^T T(u,u) W, where the columns of W are in the kernel of T(X,X).
* A dimension count gives a point u with det Q(u) nonzero. So det Q(u)^2 T(u,u) = N(u) N(u)^T with
  N polynomial and with at most eight columns.
* Restrict to the null cone. By the eight square identity and the theorem of Cassels, a sum of at
  most eight squares is zero there only if each term is zero. The cubic relation becomes A^3 = 0,
  so A^2 = 0. Thus the squared norm divides the square of the Jacobi operator.
* So each eigenprojection is quadratic on the unit sphere.

The extreme case is Theorem G of D. Goel, arXiv 2611.00546. The proof here is a different one.
The middle cases are open in the work of Y. Nikolayevsky on dimension 16 and are treated in
later sections of the same preprint.

The lemmas in the namespace Cas are adapted from the merged proof of
PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2 by @lettucrisp.
-/
-- Credit: @bigdegenenergy, @lettucrisp

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-- The eigenvalue of multiplicity eight lies strictly between the other two eigenvalues. -/
def H1 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    σ.card = 3 → (∀ t ∈ σ, 3 ≤ m t ∧ m t ≤ 8) →
    (∃ α ∈ σ, m α = 8 ∧ (∃ β ∈ σ, β < α) ∧ ∃ γ ∈ σ, α < γ) →
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ,
      ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u

/-- An eigenvalue of multiplicity seven lies strictly between the other two eigenvalues. -/
def H2 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    σ.card = 3 → (∀ t ∈ σ, 3 ≤ m t ∧ m t ≤ 8) →
    (∃ α ∈ σ, m α = 7 ∧ (∃ β ∈ σ, β < α) ∧ ∃ γ ∈ σ, α < γ) →
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ,
      ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u

namespace K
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

end K

namespace K.Cas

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

end K.Cas

namespace K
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

end K

namespace K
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

end K

namespace K
open Matrix Topology

section Reg
variable (T : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ)

/-- A polynomial matrix whose range is the kernel of the Jacobi operator. -/
private def gg (s p : ℝ) (w : Fin 16 → ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  T w w * T w w - (s * (w ⬝ᵥ w)) • T w w + (p * (w ⬝ᵥ w) ^ 2) • 1

/-- Directions in the span of the given vectors, with one coordinate equal to one. -/
private def dir {m : ℕ} (c : Fin (m + 1) → Fin 16 → ℝ) (i : Fin (m + 1)) (x : Fin m → ℝ) : Fin 16 → ℝ :=
  c i + ∑ j, x j • c (i.succAbove j)

private def par {m k : ℕ} (s p : ℝ) (c : Fin (m + 1) → Fin 16 → ℝ) (i : Fin (m + 1)) (J : Fin k → Fin 16)
    (z : (Fin m → ℝ) × (Fin k → ℝ)) : Fin 16 → ℝ :=
  fun a => ∑ r, z.2 r * gg T s p (dir c i z.1) a (J r)

lemma par_smooth {m k : ℕ} (s p : ℝ) (c : Fin (m + 1) → Fin 16 → ℝ) (i : Fin (m + 1))
    (J : Fin k → Fin 16) : ContDiff ℝ 1 (par T s p c i J) := by
  have hA : ∀ a b, ContDiff ℝ 1 fun z : (Fin m → ℝ) × (Fin k → ℝ) =>
      T (dir c i z.1) (dir c i z.1) a b := by
    intro a b
    simp only [dir, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hD : ContDiff ℝ 1 fun z : (Fin m → ℝ) × (Fin k → ℝ) => dir c i z.1 ⬝ᵥ dir c i z.1 := by
    simp only [dir, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  rw [contDiff_pi]
  intro a
  simp only [par, gg, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul]
  refine ContDiff.sum fun r _ => ContDiff.mul (by fun_prop) (ContDiff.add (ContDiff.sub
    (ContDiff.sum fun l _ => (hA _ _).mul (hA _ _)) ((contDiff_const.mul hD).mul (hA _ _)))
    ((contDiff_const.mul (hD.pow 2)).mul contDiff_const))

variable (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)

include hs ht hp in
/-- There is a point whose Jacobi kernel meets the span of the given kernel vectors only in zero. -/
theorem regular {m k : ℕ} (hmk : m + k = 15) (hr : ∀ u, u ≠ 0 → (T u u).rank = m + 1) {s p : ℝ}
    (hp0 : p ≠ 0)
    (hcub : ∀ w, T w w * (T w w * T w w) = (s * (w ⬝ᵥ w)) • (T w w * T w w) -
      (p * (w ⬝ᵥ w) ^ 2) • T w w)
    {c : Fin (m + 1) → Fin 16 → ℝ} (hc : LinearIndependent ℝ c) :
    ∃ u, ∀ a : Fin (m + 1) → ℝ, a ≠ 0 → (T u u).mulVec (∑ i, a i • c i) ≠ 0 := by
  by_contra hno
  push Not at hno
  have hsub : (Set.univ : Set (Fin 16 → ℝ)) ⊆
      ⋃ q : Fin (m + 1) × (Fin k → Fin 16), Set.range (par T s p c q.1 q.2) := by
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
    have hgu : (gg T s p w).mulVec u = (p * (w ⬝ᵥ w) ^ 2) • u := by
      rw [gg, add_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec, smul_mulVec, huw, mulVec_zero,
        smul_zero, sub_zero, zero_add, one_mulVec]
    have hg0 : T w w * gg T s p w = 0 := by
      rw [gg, Matrix.mul_add, Matrix.mul_sub, hcub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
      abel
    have hle : Submodule.span ℝ (Set.range (gg T s p w).col) ≤ LinearMap.ker (T w w).mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show (T w w).mulVec ((gg T s p w).col j) = 0
      funext a
      exact congrFun (congrFun hg0 a) j
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (gg T s p w).col)) ≤ k := by
      refine (Submodule.finrank_mono hle).trans ?_
      have h1 := LinearMap.finrank_range_add_finrank_ker (T w w).mulVecLin
      have h2 : Module.finrank ℝ (LinearMap.range (T w w).mulVecLin) = m + 1 := hr w hw0
      rw [h2, Module.finrank_fin_fun] at h1
      omega
    obtain ⟨f, hf1, hf2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
      (Set.range (gg T s p w).col)
    choose J hJ using hf1
    have hmem : u ∈ Submodule.span ℝ (Set.range f) := by
      rw [hf2]
      have h1 : (gg T s p w).mulVec u ∈ Submodule.span ℝ (Set.range (gg T s p w).col) := by
        rw [← Matrix.range_mulVecLin]
        exact ⟨u, rfl⟩
      rw [hgu] at h1
      exact (Submodule.smul_mem_iff _ (mul_ne_zero hp0 (pow_ne_zero 2 hww))).1 h1
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    obtain ⟨n, hn⟩ : ∃ n, n = Module.finrank ℝ (Submodule.span ℝ (Set.range (gg T s p w).col)) :=
      ⟨_, rfl⟩
    refine Set.mem_iUnion.2 ⟨(i, fun r => if h : r.1 < Module.finrank ℝ
      (Submodule.span ℝ (Set.range (gg T s p w).col)) then J ⟨r.1, h⟩ else 0),
      (x, fun r => if h : r.1 < Module.finrank ℝ
      (Submodule.span ℝ (Set.range (gg T s p w).col)) then z ⟨r.1, h⟩ else 0), ?_⟩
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
        (Submodule.span ℝ (Set.range (gg T s p w).col)) := r.2
      rw [dif_pos h1, dif_pos h1]
      show z r * f r a = z r * gg T s p w a (J r)
      rw [← hJ r]
      rfl
  have h1 : dimH (Set.univ : Set (Fin 16 → ℝ)) ≤ 15 := by
    refine (dimH_mono hsub).trans ?_
    rw [dimH_iUnion]
    refine iSup_le fun q => (par_smooth T s p c q.1 q.2).dimH_range_le.trans ?_
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
    rw [hmk]
    norm_num
  rw [Real.dimH_univ_eq_finrank, Module.finrank_fin_fun] at h1
  norm_num at h1

end Reg
end K

namespace K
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
lemma compress {ν : ℕ} {S : Matrix (Fin 16) (Fin 16) ℝ} (hS : S.transpose = S) (hr : S.rank = ν)
    {Z : Matrix (Fin 16) (Fin ν) ℝ} {ρ : ℝ} (hρ : ρ ≠ 0) (h : Z.transpose * S * Z = ρ • 1) :
    ρ • S = S * Z * (S * Z).transpose := by
  have h1 : LinearMap.range (S * Z).mulVecLin ≤ LinearMap.range S.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Z.mulVec v, by simp [mulVec_mulVec]⟩
  have h2 : ν ≤ (S * Z).rank := by
    have h3 : (ρ • (1 : Matrix (Fin ν) (Fin ν) ℝ)).rank = ν := by
      rw [rank_smul' _ hρ, Matrix.rank_one, Fintype.card_fin]
    calc ν = (ρ • (1 : Matrix (Fin ν) (Fin ν) ℝ)).rank := h3.symm
      _ = (Z.transpose * (S * Z)).rank := by rw [← h, Matrix.mul_assoc]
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
  have e : (Z.transpose * S).mulVec v = ρ • c := by
    rw [← mulVec_mulVec, ← hc, mulVec_mulVec, ← Matrix.mul_assoc, h, smul_mulVec, one_mulVec]
  rw [toLin'_apply, toLin'_apply, transpose_mul, hS, smul_mulVec, ← mulVec_mulVec v (S * Z), e,
    mulVec_smul, hc]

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

lemma psd_ker {A : Matrix (Fin 16) (Fin 16) ℝ} (ht : A.transpose = A)
    (hpos : ∀ v, 0 ≤ A.mulVec v ⬝ᵥ v) {v : Fin 16 → ℝ} (h : A.mulVec v ⬝ᵥ v = 0) :
    A.mulVec v = 0 := by
  have hP : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ht]
    · have := hpos x
      rw [dotProduct_comm] at this
      simpa using this
  exact (hP.dotProduct_mulVec_zero_iff v).1 (by
    rw [dotProduct_comm] at h
    simpa using h)

variable (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)

include hs ht hp in
/-- For a semidefinite Jacobi family of constant rank seven or eight with two nonzero eigenvalues,
the square of the Jacobi operator is divisible by the squared norm. -/
theorem square_div {m k : ℕ} (hmk : m + k = 15) (hm : m + 1 ≤ 8)
    (hr : ∀ u, u ≠ 0 → (T u u).rank = m + 1) {s p : ℝ} (hp0 : p ≠ 0)
    (hcub : ∀ w, T w w * (T w w * T w w) = (s * (w ⬝ᵥ w)) • (T w w * T w w) -
      (p * (w ⬝ᵥ w) ^ 2) • T w w)
    (hpos : ∀ u v, 0 ≤ (T u u).mulVec v ⬝ᵥ v) (l i : Fin 16) :
    ∃ B : Fin 16 → Fin 16 → ℝ, ∀ u,
      (T u u * T u u) l i = (u ⬝ᵥ u) * ∑ j, ∑ k, u j * u k * B j k := by
  obtain ⟨X, hXd⟩ : ∃ X : Fin 16 → ℝ, X = Pi.single 0 1 := ⟨_, rfl⟩
  have hX : X ≠ 0 := by
    rw [hXd]
    simp
  have hker : m + 1 ≤ Module.finrank ℝ (LinearMap.ker (T X X).mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (T X X).mulVecLin
    have h2 : Module.finrank ℝ (LinearMap.range (T X X).mulVecLin) = m + 1 := hr X hX
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨c0, hc0⟩ := exists_linearIndependent_of_le_finrank hker
  let c : Fin (m + 1) → Fin 16 → ℝ := fun i => (c0 i).1
  have hc : LinearIndependent ℝ c := hc0.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hcX : ∀ i, (T X X).mulVec (c i) = 0 := fun i => (c0 i).2
  let W : Matrix (Fin 16) (Fin (m + 1)) ℝ := Matrix.of fun a i => c i a
  have hW : ∀ a, W.mulVec a = ∑ i, a i • c i := by
    intro a
    funext b
    simp [W, mulVec, dotProduct, mul_comm]
  have hWX : ∀ a, (T X X).mulVec (W.mulVec a) = 0 := by
    intro a
    rw [hW, mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mulVec_smul, hcX, smul_zero]
  obtain ⟨C, hC⟩ := half (ht X X) (hr X hX) (hpos X)
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin 16 → ℝ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      Q = fun u => C * ((2 : ℝ) • T X u) * W := ⟨_, rfl⟩
  have hQa : ∀ u a, (Q u).mulVec a = C.mulVec ((2 : ℝ) • (T X u).mulVec (W.mulVec a)) := by
    intro u a
    rw [hQ]
    simp only [← mulVec_mulVec, smul_mulVec]
  have hquad : ∀ u a, (Q u).mulVec a ⬝ᵥ (Q u).mulVec a =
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
  have hgram : ∀ u, (Q u).transpose * Q u = W.transpose * T u u * W := by
    intro u
    refine eq_of_quad ?_ ?_ fun a => ?_
    · rw [transpose_mul, transpose_transpose]
    · rw [transpose_mul, transpose_mul, transpose_transpose, ht, Matrix.mul_assoc]
    · have e : ∀ {r : ℕ} (M : Matrix (Fin r) (Fin (m + 1)) ℝ) (y : Fin r → ℝ),
          M.transpose.mulVec y ⬝ᵥ a = y ⬝ᵥ M.mulVec a := by
        intro r M y
        rw [mulVec_transpose, dotProduct_mulVec]
      rw [← mulVec_mulVec, e, hquad, Matrix.mul_assoc, ← mulVec_mulVec, e, ← mulVec_mulVec]
  -- the factorization at points with invertible Q
  have hfac : ∀ u, (Q u).det ≠ 0 → ((Q u).det * (Q u).det) • T u u =
      T u u * (W * (Q u).adjugate) * (T u u * (W * (Q u).adjugate)).transpose := by
    intro u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      refine hu ?_
      have : Q 0 = 0 := by
        rw [hQ]
        simp
      rw [this, Matrix.det_zero]
    refine compress (ht u u) (hr u hu0) (mul_ne_zero hu hu) ?_
    have e1 : (W * (Q u).adjugate).transpose * T u u * (W * (Q u).adjugate) =
        (Q u).adjugate.transpose * (W.transpose * T u u * W) * (Q u).adjugate := by
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    have e2 : (Q u).adjugate.transpose * ((Q u).transpose * Q u) * (Q u).adjugate =
        (Q u * (Q u).adjugate).transpose * (Q u * (Q u).adjugate) := by
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, ← hgram, e2, mul_adjugate, transpose_smul, transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul]
  obtain ⟨u0, hu0⟩ := regular T hs ht hp hmk hr hp0 hcub hc
  have hdet0 : (Q u0).det ≠ 0 := by
    intro h0
    obtain ⟨a, ha, hQ0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hu0 a ha ?_
    rw [← hW]
    refine psd_ker (ht u0 u0) (hpos u0) ?_
    rw [← hquad, hQ0, dotProduct_zero]
  -- polynomial versions
  let PS : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin 15) ℝ) := Matrix.of fun a b =>
    ∑ j : Fin 15, MvPolynomial.C (Q (Pi.single j.succ 1) a b) * MvPolynomial.X j
  let P16 : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin 16) ℝ) :=
    PS.map (MvPolynomial.rename (Fin.succ : Fin 15 → Fin 16))
  have hP16 : ∀ u, P16.map (MvPolynomial.eval u) = Q u := by
    intro u
    have hlin : Q u = ∑ j, u j • Q (Pi.single j 1) := by
      conv_lhs => rw [vec_sum u]
      simp only [hQ, map_sum, map_smul, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm (2 : ℝ), Matrix.mul_smul, Matrix.smul_mul]
    have hzero : Q (Pi.single 0 1) = 0 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun a => ?_)
      rw [toLin'_apply, hQa, ← hXd, hWX, smul_zero, mulVec_zero]
      simp
    rw [hlin, Fin.sum_univ_succ, hzero, smul_zero, zero_add]
    ext a b
    simp [P16, PS, Matrix.sum_apply, mul_comm]
  let W16 : Matrix (Fin 16) (Fin (m + 1)) (MvPolynomial (Fin 16) ℝ) :=
    Matrix.of fun a b => MvPolynomial.C (W a b)
  let K16 : Matrix (Fin 16) (Fin (m + 1)) (MvPolynomial (Fin 16) ℝ) := W16 * P16.adjugate
  let N : Matrix (Fin 16) (Fin (m + 1)) (MvPolynomial (Fin 16) ℝ) := pA T * K16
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
  have hdet2 : P16.det = MvPolynomial.rename Fin.succ PS.det :=
    (AlgHom.map_det (MvPolynomial.rename (R := ℝ) (Fin.succ : Fin 15 → Fin 16)) PS).symm
  have hid : (P16.det * P16.det) • pA T = N * N.transpose := by
    ext1 a b
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : P16.det * (((P16.det * P16.det) • pA T) a b -
      (N * N.transpose) a b) = 0)).resolve_left hdet1)
    refine MvPolynomial.funext fun u => ?_
    rw [map_mul, map_zero, hdet]
    by_cases h0 : (Q u).det = 0
    · rw [h0, zero_mul]
    refine mul_eq_zero_of_right _ ?_
    have e1 := congrFun (congrFun (hfac u h0) a) b
    have e2 : (N * N.transpose).map (MvPolynomial.eval u) =
        T u u * (W * (Q u).adjugate) * (T u u * (W * (Q u).adjugate)).transpose := by
      rw [Matrix.map_mul, show N.transpose.map (MvPolynomial.eval u) =
        (N.map (MvPolynomial.eval u)).transpose from rfl, hN]
    have e3 := congrFun (congrFun (pA_eval T u) a) b
    have e4 := congrFun (congrFun e2 a) b
    rw [map_apply] at e3 e4
    rw [map_sub, e4, ← e1, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      map_mul, hdet, e3, sub_self]
  have hq : ∀ u : Fin 16 → ℝ, MvPolynomial.eval u q16 = u ⬝ᵥ u := by
    intro u
    simp [q16, dotProduct]
  have hcubP : pA T * (pA T * pA T) = (MvPolynomial.C s * q16) • (pA T * pA T) -
      (MvPolynomial.C p * q16 ^ 2) • pA T := by
    ext1 a b
    refine MvPolynomial.funext fun u => ?_
    have e0 : ∀ a b, MvPolynomial.eval u (pA T a b) = T u u a b := fun a b =>
      congrFun (congrFun (pA_eval T u) a) b
    have e1 := congrFun (congrFun (hcub u) a) b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at e1
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, map_sub, map_mul,
      map_sum, map_pow, MvPolynomial.eval_C, hq, e0]
    exact e1
  -- restriction to the null cone
  let ψ : MvPolynomial (Fin 16) ℝ →+* EE := φE.toRingHom
  have hψq : ψ q16 = 0 := φE_q16
  have hsm : ∀ {r t : ℕ} (x : MvPolynomial (Fin 16) ℝ) (M : Matrix (Fin r) (Fin t) _),
      (x • M).map ψ = ψ x • M.map ψ := by
    intro r t x M
    ext1 a b
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  have hunit : IsUnit (ψ (P16.det * P16.det)) := by
    have h1 : PS.det ≠ 0 := by
      intro h
      refine hdet1 ?_
      rw [hdet2, h, map_zero]
    have h2 : algebraMap (MvPolynomial (Fin 15) ℝ) KK PS.det ≠ 0 := fun h => h1
      (IsFractionRing.injective (MvPolynomial (Fin 15) ℝ) KK (h.trans (map_zero _).symm))
    have h3 : ψ P16.det = algebraMap KK EE (algebraMap (MvPolynomial (Fin 15) ℝ) KK PS.det) := by
      rw [hdet2]
      exact φE_rename _
    rw [map_mul, h3]
    have h4 := (IsUnit.mk0 _ h2).map (algebraMap KK EE)
    exact h4.mul h4
  have hzero := core hm (A := (pA T).map ψ) (W := N.map ψ) hunit (by
    rw [← hsm, hid, Matrix.map_mul, transpose_map]) (by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hcubP, Matrix.map_sub _ (map_sub ψ), hsm, hsm, map_mul,
      map_mul, map_pow, hψq]
    simp)
  have hz2 : φE ((pA T * pA T) l i) = 0 := by
    rw [← Matrix.map_mul] at hzero
    exact congrFun (congrFun hzero l) i
  obtain ⟨d, hd⟩ := φE_ker _ hz2
  have hev : ∀ u, MvPolynomial.eval u ((pA T * pA T) l i) = (T u u * T u u) l i := by
    intro u
    rw [← pA_eval T u, ← Matrix.map_mul, map_apply]
  obtain ⟨B, hB⟩ := quartic _ d hd (by
    intro r u
    rw [hev, hev]
    simp only [map_smul, LinearMap.smul_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
      smul_eq_mul]
    ring)
  exact ⟨B, fun u => by rw [← hev, hB]⟩

end Main
end K

namespace K
open Matrix

/-- Two orthogonal projections. -/
private structure Two (a1 a2 : ℝ) (J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ) : Prop where
  s1 : P1.transpose = P1
  s2 : P2.transpose = P2
  i1 : P1 * P1 = P1
  i2 : P2 * P2 = P2
  o12 : P1 * P2 = 0
  o21 : P2 * P1 = 0
  hJ : J = a1 • P1 + a2 • P2

namespace Two
variable {a1 a2 : ℝ} {J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ}

lemma sq (h : Two a1 a2 J P1 P2) : J * J = (a1 * a1) • P1 + (a2 * a2) • P2 := by
  rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
    zero_add, smul_smul]

lemma cube (h : Two a1 a2 J P1 P2) : J * (J * J) = (a1 + a2) • (J * J) - (a1 * a2) • J := by
  rw [h.sq, h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
    zero_add, smul_smul]
  module

lemma rank (h : Two a1 a2 J P1 P2) (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) : J.rank = P1.rank + P2.rank := by
  have hQ : (P1 + P2).rank = P1.rank + P2.rank := by
    have e := rank_proj (W := P1 + P2) (by rw [transpose_add, h.s1, h.s2]) (by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.i1, h.i2, h.o12, h.o21, add_zero, zero_add])
    rw [trace_add, ← rank_proj h.s1 h.i1, ← rank_proj h.s2 h.i2] at e
    exact_mod_cast e
  have e1 : J = J * (P1 + P2) := by
    rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero, zero_add]
  have e2 : P1 + P2 = J * (a1⁻¹ • P1 + a2⁻¹ • P2) := by
    rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
      zero_add, smul_smul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, one_smul]
  refine le_antisymm ?_ ?_
  · rw [e1, ← hQ]
    exact Matrix.rank_mul_le_right _ _
  · rw [← hQ, e2]
    exact Matrix.rank_mul_le_left _ _

lemma pos (h : Two a1 a2 J P1 P2) (h1 : 0 < a1) (h2 : 0 < a2) (v : Fin 16 → ℝ) :
    0 ≤ J.mulVec v ⬝ᵥ v := by
  have hP : ∀ P : Matrix (Fin 16) (Fin 16) ℝ, P.transpose = P → P * P = P →
      0 ≤ P.mulVec v ⬝ᵥ v := by
    intro P hs hi
    have e : P.mulVec v ⬝ᵥ v = P.mulVec v ⬝ᵥ P.mulVec v := by
      rw [sym_dot hs, sym_dot hs, mulVec_mulVec, hi]
    rw [e]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [h.hJ, add_mulVec, smul_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg h1.le (hP _ h.s1 h.i1)) (mul_nonneg h2.le (hP _ h.s2 h.i2))

end Two

/-- The factorization when the eigenvalue of large multiplicity is the smallest or the largest. -/
theorem final (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)
    (hc : σ.card = 3) (h3 : ∀ t ∈ σ, 1 ≤ m t) {α : ℝ} (hα : α ∈ σ) (h7 : 7 ≤ m α)
    (hext : (∀ s ∈ σ, s ≠ α → α < s) ∨ (∀ s ∈ σ, s ≠ α → s < α)) :
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u := by
  classical
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ∀ s ∈ σ, s ≠ α → 0 < ε * (s - α) := by
    rcases hext with h1 | h1
    · exact ⟨1, fun s hs hsα => by have := h1 s hs hsα; linarith⟩
    · exact ⟨-1, fun s hs hsα => by have := h1 s hs hsα; linarith⟩
  obtain ⟨β, γ, hβγ, herase⟩ := Finset.card_eq_two.1
    (show (σ.erase α).card = 2 by have := Finset.card_erase_add_one hα; omega)
  have hβ' : β ∈ σ.erase α := by rw [herase]; simp
  have hγ' : γ ∈ σ.erase α := by rw [herase]; simp
  have hβα : β ≠ α := Finset.ne_of_mem_erase hβ'
  have hγα : γ ≠ α := Finset.ne_of_mem_erase hγ'
  have hβ := Finset.mem_of_mem_erase hβ'
  have hγ := Finset.mem_of_mem_erase hγ'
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
  have hsum : ∀ (f : ℝ → Matrix (Fin 16) (Fin 16) ℝ), ∑ t ∈ σ, f t = f α + (f β + f γ) := by
    intro f
    rw [← Finset.add_sum_erase σ f hα, herase, Finset.sum_pair hβγ]
  have hrk : ∀ t ∈ σ, ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (E t u).rank = m t := by
    intro t htσ u hu
    obtain ⟨k1, k2, k3, -⟩ := (h u hu).1 t htσ
    have e := rank_proj k1 k2
    rw [k3] at e
    exact_mod_cast e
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
  have hTwo : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → Two (ε * (β - α)) (ε * (γ - α)) (T u u) (E β u) (E γ u) := by
    intro u hu
    obtain ⟨k1, k2, k3⟩ := h u hu
    refine ⟨(k1 β hβ).1, (k1 γ hγ).1, (k1 β hβ).2.1, (k1 γ hγ).2.1, k2 β hβ γ hγ hβγ, k2 γ hγ β hβ hβγ.symm, ?_⟩
    have e : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        α • E α u + (β • E β u + γ • E γ u) := by
      rw [← hsum fun t => t • E t u]
      have e4 : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * (1 - vecMulVec u u) =
          Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hJu]
        simp
      conv_lhs => rw [← e4, ← k3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs => (k1 s hs).2.2.2
    rw [hsh u hu, e, ← k3, hsum fun t => E t u]
    module
  have hm15 : m α + (m β + m γ) = 15 := by
    have he : (Pi.single 0 1 : Fin 16 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
    obtain ⟨k1, -, k3⟩ := h _ he
    have e1 := congrArg Matrix.trace k3
    rw [hsum fun t => E t _, trace_add, trace_add, (k1 α hα).2.2.1, (k1 β hβ).2.2.1,
      (k1 γ hγ).2.2.1, trace_sub, trace_one, trace_vecMulVec, he, Fintype.card_fin] at e1
    have e2 : ((m α + (m β + m γ) : ℕ) : ℝ) = ((15 : ℕ) : ℝ) := by
      push_cast
      rw [e1]
      norm_num
    exact_mod_cast e2
  obtain ⟨a1, ha1⟩ : ∃ a, a = ε * (β - α) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, a = ε * (γ - α) := ⟨_, rfl⟩
  have h1 : 0 < a1 := ha1 ▸ hε β hβ hβα
  have h2 : 0 < a2 := ha2 ▸ hε γ hγ hγα
  have h12 : a1 ≠ a2 := by
    intro h12
    have hε0 : ε ≠ 0 := by
      rintro rfl
      rw [ha1, zero_mul] at h1
      exact lt_irrefl _ h1
    rw [ha1, ha2] at h12
    exact hβγ (sub_left_injective (mul_left_cancel₀ hε0 h12))
  rw [← ha1, ← ha2] at hTwo
  have hTs : ∀ (r : ℝ) v, T (r • v) (r • v) = (r * r) • T v v := fun r v => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  have hmβ := h3 β hβ
  obtain ⟨μ, hμ⟩ : ∃ μ, μ + 1 = m β + m γ := ⟨m β + m γ - 1, by omega⟩
  have hr : ∀ u, u ≠ 0 → (T u u).rank = μ + 1 := by
    intro u hu
    obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hu
    rw [hTs, rank_smul' _ (mul_ne_zero hr0 hr0), (hTwo v hv).rank h1.ne' h2.ne', hrk β hβ v hv,
      hrk γ hγ v hv, hμ]
  have hnn : ∀ (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 → (r • v) ⬝ᵥ (r • v) = r * r := by
    intro r v hv
    rw [smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]
  have hcub : ∀ w, T w w * (T w w * T w w) = ((a1 + a2) * (w ⬝ᵥ w)) • (T w w * T w w) -
      ((a1 * a2) * (w ⬝ᵥ w) ^ 2) • T w w := by
    intro w
    by_cases hw : w = 0
    · subst hw
      simp
    obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
    rw [hTs, hnn r v hv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, (hTwo v hv).cube]
    module
  have hpos : ∀ u v, 0 ≤ (T u u).mulVec v ⬝ᵥ v := by
    intro u v
    by_cases hu : u = 0
    · subst hu
      simp
    obtain ⟨r, w, hr0, hw, rfl⟩ := normalize hu
    rw [hTs, smul_mulVec, smul_dotProduct, smul_eq_mul]
    exact mul_nonneg (mul_self_nonneg r) ((hTwo w hw).pos h1 h2 v)
  have hsq := square_div T hs ht hp (m := μ) (k := 15 - μ) (by omega) (by omega) hr
    (mul_pos h1 h2).ne' hcub hpos
  choose B hB using hsq
  have hne : a1 * (a1 - a2) ≠ 0 := mul_ne_zero h1.ne' (sub_ne_zero.2 h12)
  refine ⟨β, hβ, fun i l j k => (a1 * (a1 - a2))⁻¹ *
    (B l i j k - a2 * T (Pi.single j 1) (Pi.single k 1) l i), fun u hu => ?_⟩
  have H := hTwo u hu
  have e3 : E β u = (a1 * (a1 - a2))⁻¹ • (T u u * T u u - a2 • T u u) := by
    rw [eq_inv_smul_iff₀ hne, H.sq, H.hJ]
    module
  have hu' : u ⬝ᵥ u = 1 := hu
  have e4 : ∀ l i, T u u l i = ∑ j, ∑ k, u j * u k * T (Pi.single j 1) (Pi.single k 1) l i := by
    intro l i
    conv_lhs => rw [vec_sum u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e3]
  ext l i
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, hB, hu', one_mul, e4, of_apply]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end K

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 R σ m E hR h hc hm h7
  obtain ⟨α, hα, h7⟩ := h7
  by_cases hmid : (∃ β ∈ σ, β < α) ∧ ∃ γ ∈ σ, α < γ
  · have h8 : m α = 8 ∨ m α = 7 := by
      have := (hm α hα).2
      omega
    rcases h8 with h8 | h8
    · exact h1 R σ m E hR h hc hm ⟨α, hα, h8, hmid⟩
    · exact h2 R σ m E hR h hc hm ⟨α, hα, h8, hmid⟩
  · refine K.final R σ m E hR h hc (fun t ht => le_trans (by norm_num) (hm t ht).1) hα h7 ?_
    rcases not_and_or.1 hmid with hn | hn
    · exact Or.inl fun s hs hne => lt_of_le_of_ne (not_lt.1 fun hl => hn ⟨s, hs, hl⟩) hne.symm
    · exact Or.inr fun s hs hne => lt_of_le_of_ne (not_lt.1 fun hl => hn ⟨s, hs, hl⟩) hne

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
