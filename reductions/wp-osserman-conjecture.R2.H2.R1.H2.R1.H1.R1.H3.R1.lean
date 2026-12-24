import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-
Dimension 8 (Nikolayevsky 2004): Jacobi decomposition of an algebraic Osserman curvature tensor.

Proved here:
* the tangent spectral theorem: the Jacobi operator at a unit vector u splits the tangent space of
  the sphere at u into eigenprojections, whose ranks are the multiplicities of the roots of P with
  one root 0 removed;
* with at most two distinct tangent eigenvalues, each eigenprojection is the Jacobi operator of an
  algebraic curvature tensor (a combination of R and the tensor of constant curvature one);
* eigenprojections for different eigenvalues are orthogonal and add up to the tangent projection;
* an algebraic curvature tensor with Jacobi operators of rank one is split by polarization;
* the eigenvalue of largest multiplicity is used as the scalar part, so all the other
  multiplicities are at most 3, and the rank-one pieces of all the other blocks are assembled into
  one family of pairwise orthogonal quadratic rank-one tangent projections.

Remaining hypotheses:
* H1: at least three distinct tangent eigenvalues: every eigenprojection of the Jacobi operator is
  the Jacobi operator of an algebraic curvature tensor.
* H2: an algebraic curvature tensor on R^8 whose Jacobi operators are projections of rank 2 on the
  unit sphere splits into two orthogonal quadratic rank-one projections.
* H3: the same for rank 3, with three rank-one projections.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1

open scoped BigOperators
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1 (pair_symm spec_decomp zero_mem_roots compl
  eq_zero_of_proj_trace_zero bilProj_props cliffTensor_skew1 cliffTensor_bianchi
  cliffTensor_jacobi)

/-- Quadratic eigenprojections: for an algebraic Osserman curvature tensor on R^8 with at least
three distinct eigenvalues on the tangent spaces of the unit sphere, each eigenprojection of the
Jacobi operator is the Jacobi operator of an algebraic curvature tensor. -/
def H1 : Prop :=
  ∀ (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (P : Polynomial ℝ), ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
    3 ≤ (P.roots.erase 0).toFinset.card →
    ∀ t ∈ (P.roots.erase 0).toFinset,
    ∃ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, (((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧ ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = (((P.roots.erase 0).count t) : ℕ) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        t • (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l))

/-- An algebraic curvature tensor on R^8 whose Jacobi operators are projections of rank 2 on the
unit sphere splits into two orthogonal quadratic rank-one tangent projections. -/
def H2 : Prop :=
  ∀ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = 2) →
    (∃ B : Fin 2 → (Fin 8 → ℝ) → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ,
      (∀ s x y, B s x y = B s y x) ∧
      (∀ s (c : ℝ) x y, B s (fun i => c * x i) y = c • B s x y) ∧
      (∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1) ∧
      (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        ∑ s, B s u u)

/-- An algebraic curvature tensor on R^8 whose Jacobi operators are projections of rank 3 on the
unit sphere splits into three pairwise orthogonal quadratic rank-one tangent projections. -/
def H3 : Prop :=
  ∀ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = 3) →
    (∃ B : Fin 3 → (Fin 8 → ℝ) → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ,
      (∀ s x y, B s x y = B s y x) ∧
      (∀ s (c : ℝ) x y, B s (fun i => c * x i) y = c • B s x y) ∧
      (∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1) ∧
      (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        ∑ s, B s u u)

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

/-- With at most two distinct tangent eigenvalues each eigenprojection is the Jacobi operator of an
algebraic curvature tensor. -/
lemma low (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    {R : Fin n → Fin n → Fin n → Fin n → ℝ} {P : Polynomial ℝ} (hR : ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)))
    (hP : ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 → (Jac R u).charpoly = P)
    (hc : (P.roots.erase 0).toFinset.card ≤ 2) (t : ℝ) (ht : t ∈ (P.roots.erase 0).toFinset) :
    ∃ S, (((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧ ∀ u, ∑ i, u i * u i = 1 →
      Jac S u * Jac S u = Jac S u ∧ (Jac S u).trace = (((P.roots.erase 0).count t) : ℕ) ∧
      Jac R u * Jac S u = t • Jac S u) := by
  obtain ⟨KT, hK⟩ : ∃ KT : Fin n → Fin n → Fin n → Fin n → ℝ, ∀ i j k l, KT i j k l =
      (if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0) := ⟨_, fun _ _ _ _ => rfl⟩
  have key : ∃ S, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧ ∀ u, ∑ i, u i * u i = 1 → ∀ E : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t ∈ (P.roots.erase 0).toFinset, Jac R u * E t = t • E t) →
      ∑ t ∈ (P.roots.erase 0).toFinset, E t = 1 - Matrix.vecMulVec u u → Jac S u = E t := by
    have hc' : ((P.roots.erase 0).toFinset.erase t).card ≤ 1 := by
      rw [Finset.card_erase_of_mem ht]; omega
    rcases Finset.card_le_one_iff_subset_singleton.1 hc' with ⟨s, hs⟩
    rcases Finset.subset_singleton_iff.1 hs with h0 | h1
    · refine ⟨KT, (kt_curv hK), fun u hu E _ hE => ?_⟩
      rw [← Finset.add_sum_erase _ _ ht, h0, Finset.sum_empty, add_zero] at hE
      rw [kt_jac hJ hK hu, hE]
    · have hsT : s ∈ (P.roots.erase 0).toFinset.erase t := by rw [h1]; simp
      have hst : t - s ≠ 0 := sub_ne_zero.2 (Ne.symm (Finset.ne_of_mem_erase hsT))
      refine ⟨_, curv_comb hR (kt_curv hK) (t - s)⁻¹ s (fun _ _ _ _ => rfl), fun u hu E hM hE => ?_⟩
      rw [← Finset.add_sum_erase _ _ ht, h1, Finset.sum_singleton] at hE
      have hM' : Jac R u = t • E t + s • E s := by
        rw [← hM t ht, ← hM s (Finset.mem_of_mem_erase hsT), ← Matrix.mul_add, hE,
          mul_tan (jac_self hJ hR u)]
      rw [jac_comb hJ, kt_jac hJ hK hu, ← hE, hM']
      have : t • E t + s • E s - s • (E t + E s) = (t - s) • E t := by
        rw [smul_add, sub_smul]; abel
      rw [this, smul_smul, inv_mul_cancel₀ hst, one_smul]
  obtain ⟨S, hS, hSE⟩ := key
  refine ⟨S, hS, fun u hu => ?_⟩
  obtain ⟨E, hE, hsum⟩ := tan_spec (jac_symm hJ hR u) hu (jac_self hJ hR u)
  rw [hP u hu] at hE hsum
  rw [hSE u hu E (fun s hs => (hE s hs).2.2) hsum]
  exact hE t ht

/-- Rank one: polarization gives the splitting. -/
lemma split_one (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    {S : Fin n → Fin n → Fin n → Fin n → ℝ} (hS : ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)))
    (h2 : ∀ u, ∑ i, u i * u i = 1 → Jac S u * Jac S u = Jac S u)
    (h3 : ∀ u, ∑ i, u i * u i = 1 → (Jac S u).trace = 1) : (∃ B : Fin 1 → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
      (∀ s x y, B s x y = B s y x) ∧
      (∀ s (c : ℝ) x y, B s (fun i => c * x i) y = c • B s x y) ∧
      (∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1) ∧
      (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0) ∧
      ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 → Jac S u = ∑ s, B s u u) := by
  let BP : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun x y =>
    (1 : ℝ)⁻¹ • ((Matrix.of fun l i => (1 / 2 : ℝ) * ∑ j, ∑ k, (x j * y k + y j * x k) * S i j k l) -
      (0 : ℝ) • ((∑ j, x j * y j) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        (1 / 2 : ℝ) • (Matrix.vecMulVec x y + Matrix.vecMulVec y x)))
  have bp := bilProj_props S 1 0 (BP := BP) (fun _ _ => rfl)
  have hB : ∀ u, ∑ i, u i * u i = 1 → BP u u = Jac S u := by
    intro u hu
    rw [bp.2.2.2 u hu, zero_smul, sub_zero, inv_one, one_smul, hJ]
  refine ⟨fun _ => BP, fun _ => bp.1, fun _ => bp.2.1, fun _ => bp.2.2.1, fun _ u hu => ?_,
    fun _ u hu => ?_, fun _ u hu => ?_, fun _ u hu => ?_, fun s t u hst _ => ?_, fun u hu => ?_⟩
  · dsimp only; rw [hB u hu]; exact jac_symm hJ hS u
  · dsimp only; rw [hB u hu]; exact h2 u hu
  · dsimp only; rw [hB u hu]; exact jac_self hJ hS u
  · dsimp only; rw [hB u hu]; exact h3 u hu
  · exact absurd (Subsingleton.elim s t) hst
  · simp only [Finset.univ_unique, Finset.sum_singleton]; rw [hB u hu]

end Tools

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1.H3 := by
  intro hH1 hH2 hH3 R P h1 h2 h3 hP
  obtain ⟨Jac, hJ⟩ : ∃ Jac : (Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) → (Fin 8 → ℝ) →
      Matrix (Fin 8) (Fin 8) ℝ, ∀ S u, Jac S u =
        Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l := ⟨_, fun _ _ => rfl⟩
  have hR : ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) := ⟨h1, h2, h3⟩
  have hP' : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Jac R u).charpoly = P := by
    simpa only [hJ] using hP
  -- one eigentensor for each tangent eigenvalue
  have hEig : ∀ t ∈ (P.roots.erase 0).toFinset,
      ∃ S, (((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧ ∀ u, ∑ i, u i * u i = 1 →
      Jac S u * Jac S u = Jac S u ∧ (Jac S u).trace = (((P.roots.erase 0).count t) : ℕ) ∧
      Jac R u * Jac S u = t • Jac S u) := by
    by_cases hc : 3 ≤ (P.roots.erase 0).toFinset.card
    · simp only [hJ]
      exact hH1 R P hR hP hc
    · exact low hJ hR hP' (by omega)
  -- the tangent multiplicities add up to 7
  have hcard : (P.roots.erase 0).card = 7 := by
    let u0 : Fin 8 → ℝ := fun a => if a = 0 then 1 else 0
    have hu0 : ∑ i, u0 i * u0 i = 1 := by simp [u0]
    have a1 := (spec_decomp (jac_symm hJ hR u0)).1
    have a2 := zero_mem_roots (jac_symm hJ hR u0) hu0 (jac_self hJ hR u0)
    rw [hP' u0 hu0] at a1 a2
    rw [Multiset.card_erase_of_mem a2, a1]; rfl
  generalize P.roots.erase 0 = ρ at hEig hcard
  have hsumc : ∑ t ∈ ρ.toFinset, ρ.count t = 7 := by
    rw [Multiset.toFinset_sum_count_eq, hcard]
  have hne : ρ.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsumc
    omega
  choose! S hS using hEig
  -- orthogonality and completeness of the eigenprojections
  have horth : ∀ s ∈ ρ.toFinset, ∀ t ∈ ρ.toFinset, s ≠ t → ∀ u, ∑ i, u i * u i = 1 →
      Jac (S s) u * Jac (S t) u = 0 := by
    intro s hs t ht hst u hu
    have a1 := ((hS s hs).2 u hu).2.2
    have a2 := ((hS t ht).2 u hu).2.2
    have a3 : Jac (S s) u * Jac R u = s • Jac (S s) u := by
      have h := congrArg Matrix.transpose a1
      rwa [Matrix.transpose_mul, Matrix.transpose_smul, jac_symm hJ (hS s hs).1, jac_symm hJ hR] at h
    have a4 : s • (Jac (S s) u * Jac (S t) u) = t • (Jac (S s) u * Jac (S t) u) := by
      rw [← Matrix.smul_mul, ← a3, Matrix.mul_assoc, a2, Matrix.mul_smul]
    rw [← sub_eq_zero, ← sub_smul] at a4
    exact (smul_eq_zero.1 a4).resolve_left (sub_ne_zero.2 hst)
  have hcomplete : ∀ u, ∑ i, u i * u i = 1 →
      ∑ t ∈ ρ.toFinset, Jac (S t) u = 1 - Matrix.vecMulVec u u := by
    intro u hu
    have hW := sum_proj ρ.toFinset (fun t => Jac (S t) u) u
      (fun t ht => jac_symm hJ (hS t ht).1 u) (fun t ht => ((hS t ht).2 u hu).1)
      (fun t ht => jac_self hJ (hS t ht).1 u) (fun s hs t ht hst => horth s hs t ht hst u hu)
    have hC := compl hu hW.1 hW.2.1 hW.2.2
    have htr : (∑ t ∈ ρ.toFinset, Jac (S t) u).trace = 7 := by
      rw [Matrix.trace_sum, Finset.sum_congr rfl fun t ht => ((hS t ht).2 u hu).2.1]
      exact_mod_cast hsumc
    refine (sub_eq_zero.1 (eq_zero_of_proj_trace_zero hC.1 hC.2.1 ?_)).symm
    rw [hC.2.2.2, htr]; norm_num
  have hM : ∀ u, ∑ i, u i * u i = 1 → Jac R u = ∑ t ∈ ρ.toFinset, t • Jac (S t) u := by
    intro u hu
    conv_lhs => rw [← mul_tan (jac_self hJ hR u), ← hcomplete u hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => ((hS t ht).2 u hu).2.2
  -- the eigenvalue of largest multiplicity is the scalar part
  obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image ρ.toFinset (fun t => ρ.count t) hne
  have hsplit : ∀ t ∈ ρ.toFinset.erase t0, (∃ B : Fin (ρ.count t) → (Fin 8 → ℝ) → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ,
      (∀ s x y, B s x y = B s y x) ∧
      (∀ s (c : ℝ) x y, B s (fun i => c * x i) y = c • B s x y) ∧
      (∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1) ∧
      (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → Jac (S t) u = ∑ s, B s u u) := by
    intro t ht
    have ht' := Finset.mem_of_mem_erase ht
    have b1 : 1 ≤ ρ.count t := Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 ht')
    have b2 := hmax t ht'
    have b3 : ρ.count t0 + ρ.count t ≤ 7 := by
      rw [← hsumc, ← Finset.add_sum_erase _ _ ht0]
      exact Nat.add_le_add_left (Finset.single_le_sum (f := fun t => ρ.count t)
        (fun _ _ => Nat.zero_le _) ht) _
    have hs := hS t ht'
    have hq : ρ.count t = 1 ∨ ρ.count t = 2 ∨ ρ.count t = 3 := by
      omega
    rcases hq with hq | hq | hq <;> rw [hq] at hs ⊢
    · exact split_one hJ hs.1 (fun u hu => (hs.2 u hu).1)
        (fun u hu => by simpa using (hs.2 u hu).2.1)
    · have q1 := fun u hu => (hs.2 u hu).1
      have q2 : ∀ u, ∑ i, u i * u i = 1 → (Jac (S t) u).trace = 2 := fun u hu => by
        simpa using (hs.2 u hu).2.1
      simp only [hJ] at q1 q2 ⊢
      exact hH2 _ hs.1 q1 q2
    · have q1 := fun u hu => (hs.2 u hu).1
      have q2 : ∀ u, ∑ i, u i * u i = 1 → (Jac (S t) u).trace = 3 := fun u hu => by
        simpa using (hs.2 u hu).2.1
      simp only [hJ] at q1 q2 ⊢
      exact hH3 _ hs.1 q1 q2
  have hsplit' : ∀ t : {t // t ∈ ρ.toFinset.erase t0}, (∃ B : Fin (ρ.count t.1) → (Fin 8 → ℝ) → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ,
      (∀ s x y, B s x y = B s y x) ∧
      (∀ s (c : ℝ) x y, B s (fun i => c * x i) y = c • B s x y) ∧
      (∀ s x y z, B s (fun i => x i + y i) z = B s x z + B s y z) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).transpose = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → B s u u * B s u u = B s u u) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).mulVec u = 0) ∧
      (∀ s u, ∑ i, u i * u i = 1 → (B s u u).trace = 1) ∧
      (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → B s u u * B t u u = 0) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → Jac (S t.1) u = ∑ s, B s u u) :=
    fun t => hsplit t.1 t.2
  choose B b1 b2 b3 b4 b5 b6 b7 b8 b9 using hsplit'
  -- assemble all blocks
  let ι := Σ t : {t // t ∈ ρ.toFinset.erase t0}, Fin (ρ.count t.1)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hleft : ∀ t i u, ∑ i, u i * u i = 1 → B t i u u * Jac (S t.1) u = B t i u u := by
    intro t i u hu
    rw [b9 t u hu, Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => b8 t i j u (Ne.symm hj) hu), b5 t i u hu]
  have hright : ∀ t i u, ∑ i, u i * u i = 1 → Jac (S t.1) u * B t i u u = B t i u u := by
    intro t i u hu
    rw [b9 t u hu, Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => b8 t j i u hj hu), b5 t i u hu]
  have hcross : ∀ p q : ι, p ≠ q → ∀ u, ∑ i, u i * u i = 1 →
      B p.1 p.2 u u * B q.1 q.2 u u = 0 := by
    rintro ⟨s, i⟩ ⟨t, j⟩ hpq u hu
    by_cases hst : s = t
    · subst hst
      exact b8 s i j u (fun h => hpq (by rw [h])) hu
    · have ho := horth s.1 (Finset.mem_of_mem_erase s.2) t.1 (Finset.mem_of_mem_erase t.2)
        (fun h => hst (Subtype.ext h)) u hu
      dsimp only
      rw [← hleft s i u hu, ← hright t j u hu, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Jac (S s.1) u), ho, Matrix.zero_mul, Matrix.mul_zero]
  refine ⟨Fintype.card ι, t0, fun s => ((e s).1.1 - t0) / 3, fun s => B (e s).1 (e s).2,
    fun s => b1 _ _, fun s => b2 _ _, fun s => b3 _ _, fun s => b4 _ _, fun s => b5 _ _,
    fun s => b6 _ _, fun s => b7 _ _,
    fun s t u hst hu => hcross (e s) (e t) (fun h => hst (e.injective h)) u hu, fun u hu => ?_⟩
  rw [← hJ R u]
  have hsum : ∑ s, (3 * (((e s).1.1 - t0) / 3)) • B (e s).1 (e s).2 u u =
      ∑ t ∈ ρ.toFinset.erase t0, (t - t0) • Jac (S t) u := by
    rw [Equiv.sum_comp e (fun p : ι => (3 * ((p.1.1 - t0) / 3)) • B p.1 p.2 u u),
      Fintype.sum_sigma, ← Finset.sum_coe_sort (ρ.toFinset.erase t0)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [b9 t u hu, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring
  rw [hsum, hM u hu, ← hcomplete u hu, ← Finset.add_sum_erase _ _ ht0,
    ← Finset.add_sum_erase _ (fun t => Jac (S t) u) ht0, smul_add, Finset.smul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← add_smul]
  congr 1
  ring

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1
