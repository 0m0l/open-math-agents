import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-
Multiplicity bound for algebraic Osserman curvature tensors in dimensions n >= 12, n % 4 = 0,
n different from 16.

Proved here:
* the shifted operator J(u) + K u u^T has a constant characteristic polynomial with a simple root K,
  so its Lagrange eigenprojections are continuous tangent projection fields on the unit sphere;
* sums of eigenprojections are tangent projection fields of constant rank;
* a counting argument: if every tangent projection field of rank r <= (n-2)/2 satisfies
  3 r + 3 <= n and (r+1)^2 < 4 n, then one eigenvalue has a multiplicity n - 1 - nu with nu in the
  same range.

Remaining hypotheses (both pure topology of spheres):
* H1: a continuous field of tangent r-planes with 2 r + 2 <= n on the unit sphere of R^n gives r
  continuous orthonormal tangent vector fields (Steenrod, clutching and conjugation in SO(n-1)).
* H2: numerical form of the Adams vector field theorem for n >= 12, n % 4 = 0, n different from 16.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1

open scoped BigOperators
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1 (spec_decomp zero_mem_roots compl
  eq_zero_of_proj_trace_zero pair_symm)
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1 (deflate_eval poly_eq_of_ne jac_self)

/-- A field of tangent r-planes of at most half the dimension on the sphere gives r orthonormal
tangent vector fields. -/
def H1 : Prop :=
  ∀ n r : ℕ, 2 * r + 2 ≤ n →
    ∀ Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).trace = r) →
    ∃ w : Fin r → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
      (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
      ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0

/-- Numerical form of the Adams theorem: r orthonormal tangent vector fields on the unit sphere of
R^n with 2 r + 2 <= n, n >= 12 divisible by 4 and different from 16, exist only when 3 r + 3 <= n
and (r+1)^2 < 4 n. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n % 4 = 0 → n ≠ 16 → ∀ r : ℕ, 2 * r + 2 ≤ n →
    (∃ w : Fin r → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
      (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
      ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0) →
    3 * r + 3 ≤ n ∧ (r + 1) ^ 2 < 4 * n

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

/-- If every partial sum of the multiplicities in the lower half is small, then one multiplicity is
large. -/
lemma counting {n : ℕ} (hn : 12 ≤ n) (h4 : n % 4 = 0) (S : Finset ℝ) (m : ℝ → ℕ)
    (hm : ∑ t ∈ S, m t = n - 1)
    (h : ∀ T ⊆ S, 2 * (∑ t ∈ T, m t) + 2 ≤ n →
      3 * (∑ t ∈ T, m t) + 3 ≤ n ∧ (∑ t ∈ T, m t + 1) ^ 2 < 4 * n) :
    ∃ a ∈ S, 3 * (∑ t ∈ S.erase a, m t) + 3 ≤ n ∧ (∑ t ∈ S.erase a, m t + 1) ^ 2 < 4 * n := by
  by_contra hno
  push Not at hno
  have hbig : ∀ a ∈ S, 2 * m a + 2 ≤ n := by
    intro a ha
    by_contra hlt
    have h1 := Finset.add_sum_erase S m ha
    have h2 := h (S.erase a) (Finset.erase_subset _ _) (by omega)
    exact absurd h2.2 (not_lt.2 (hno a ha h2.1))
  have hsm : ∀ a ∈ S, 3 * m a + 3 ≤ n := by
    intro a ha
    have := h {a} (Finset.singleton_subset_iff.2 ha) (by simpa using hbig a ha)
    simpa using this.1
  have hall : ∀ T : Finset ℝ, T ⊆ S → 3 * (∑ t ∈ T, m t) + 3 ≤ n := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      omega
    | insert a T ha ih =>
      intro hT
      have h1 := ih ((Finset.subset_insert _ _).trans hT)
      have h2 := hsm a (hT (Finset.mem_insert_self _ _))
      have h3 := Finset.sum_sdiff hT (f := m)
      rw [Finset.sum_insert ha] at h3 ⊢
      by_cases h5 : 2 * (m a + ∑ t ∈ T, m t) + 2 ≤ n
      · have := h (insert a T) hT (by rw [Finset.sum_insert ha]; exact h5)
        rw [Finset.sum_insert ha] at this
        exact this.1
      · have := (h (S \ insert a T) Finset.sdiff_subset (by omega)).1
        omega
  have := hall S (Finset.Subset.refl _)
  omega

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro hH1 hH2 n hn h4 h16 R P h1 h2 h3 hP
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
  obtain ⟨a, haS, hν1, hν2⟩ := counting hn h4 S (fun t => P'.roots.count t) hsum (by
    intro T hT h2T
    refine hH2 n hn h4 h16 _ h2T (hH1 n _ h2T (fun u => ∑ t ∈ T, F u t) ?_
      (fun u hu => (psum T hT u hu).1) (fun u hu => (psum T hT u hu).2.1)
      (fun u hu => (psum T hT u hu).2.2.1) (fun u hu => (psum T hT u hu).2.2.2))
    refine Continuous.continuousOn (continuous_finsetSum _ fun t _ => ?_)
    simp only [hF]
    exact (q t).continuous_aeval.comp hAc)
  refine ⟨a, ∑ t ∈ S.erase a, P'.roots.count t, hν1, hν2, fun u hu => ?_⟩
  obtain ⟨a1, a2⟩ := props u hu
  have hu' : u ⬝ᵥ u = 1 := hu
  have hone : ∑ t ∈ S, F u t = 1 - Matrix.vecMulVec u u := by
    obtain ⟨b1, b2, b3, b4⟩ := psum S (Finset.Subset.refl _) u hu
    obtain ⟨c1, c2, c3, c4⟩ := compl hu b1 b2 b3
    refine (sub_eq_zero.1 (eq_zero_of_proj_trace_zero c1 c2 ?_)).symm
    rw [c4, b4, hsum, Nat.cast_sub (by omega)]
    push_cast
    ring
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

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
