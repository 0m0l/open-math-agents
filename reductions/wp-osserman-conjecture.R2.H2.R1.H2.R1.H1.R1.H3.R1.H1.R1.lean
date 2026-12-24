import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-
Dimension 8, at least three distinct tangent eigenvalues: the eigenprojections of the Jacobi operator
of an algebraic Osserman curvature tensor are Jacobi operators of algebraic curvature tensors.

Proved here:
* the tangent spectral data of the Jacobi operator: symmetric, idempotent, pairwise orthogonal
  eigenprojections with constant ranks that add up to the tangent projection;
* the peeling step: if one eigenprojection is quadratic, its eigenvalue can be moved to any other
  eigenvalue by a change of the curvature tensor, and this keeps all the other eigenprojections;
* the induction on the number of distinct tangent eigenvalues, down to two eigenvalues, where all the
  eigenprojections are linear combinations of the Jacobi operator and the tangent projection.
So one quadratic eigenprojection in each spectral type is enough.

Remaining hypotheses, by spectral type:
* H1: three eigenvalues, the largest or the smallest one is simple.
* H2: three eigenvalues, the middle one is simple.
* H3: three eigenvalues, no simple one (multiplicities 2, 2, 3).
* H4: at least four eigenvalues.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

open scoped BigOperators
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1 (jac_symm jac_self kt_curv kt_jac jac_comb
  curv_comb mul_tan tan_spec)

/-- Three tangent eigenvalues, one extreme (largest or smallest) eigenvalue is simple: its
eigenprojection is quadratic. -/
def H1 : Prop :=
  ∀ (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ t ∈ σ, 1 ≤ m t) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    σ.card = 3 → ∀ t ∈ σ, m t = 1 → ((∀ s ∈ σ, s ≤ t) ∨ (∀ s ∈ σ, t ≤ s)) →
    ∃ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = E t u

/-- Three tangent eigenvalues, the middle eigenvalue is simple: its eigenprojection is quadratic. -/
def H2 : Prop :=
  ∀ (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ t ∈ σ, 1 ≤ m t) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    σ.card = 3 → ∀ t ∈ σ, m t = 1 → ¬ ((∀ s ∈ σ, s ≤ t) ∨ (∀ s ∈ σ, t ≤ s)) →
    ∃ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = E t u

/-- Three tangent eigenvalues, no simple one (multiplicities 2, 2, 3): some eigenprojection is
quadratic. -/
def H3 : Prop :=
  ∀ (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ t ∈ σ, 1 ≤ m t) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    σ.card = 3 → (∀ t ∈ σ, 2 ≤ m t) →
    ∃ t ∈ σ, ∃ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = E t u

/-- At least four tangent eigenvalues: some simple eigenvalue has a quadratic eigenprojection. -/
def H4 : Prop :=
  ∀ (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ t ∈ σ, 1 ≤ m t) →
    (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    4 ≤ σ.card →
    ∃ t ∈ σ, m t = 1 ∧ ∃ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = E t u

section Tools

variable {Jac : (Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ}
  {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ}

lemma exists_kt : ∃ KT : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ∀ i j k l, KT i j k l =
      (if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0) := ⟨_, fun _ _ _ _ => rfl⟩

/-- At most two tangent eigenvalues. -/
lemma two (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    {R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ} (hR : ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)))
    (hD : (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        Jac R u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)) (hc : σ.card ≤ 2) (t : ℝ) (ht : t ∈ σ) : ∃ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → Jac S u = E t u := by
  obtain ⟨KT, hK⟩ := exists_kt
  have hc' : (σ.erase t).card ≤ 1 := by
    rw [Finset.card_erase_of_mem ht]; omega
  rcases Finset.card_le_one_iff_subset_singleton.1 hc' with ⟨s, hs⟩
  rcases Finset.subset_singleton_iff.1 hs with h0 | h1
  · refine ⟨KT, (kt_curv hK), fun u hu => ?_⟩
    obtain ⟨_, _, hE⟩ := hD u hu
    rw [← Finset.add_sum_erase _ _ ht, h0, Finset.sum_empty, add_zero] at hE
    rw [kt_jac hJ hK hu, hE]
  · have hsT : s ∈ σ.erase t := by rw [h1]; simp
    have hst : t - s ≠ 0 := sub_ne_zero.2 (Ne.symm (Finset.ne_of_mem_erase hsT))
    refine ⟨_, curv_comb hR (kt_curv hK) (t - s)⁻¹ s (fun _ _ _ _ => rfl), fun u hu => ?_⟩
    obtain ⟨hM, _, hE⟩ := hD u hu
    rw [← Finset.add_sum_erase _ _ ht, h1, Finset.sum_singleton] at hE
    have hM' : Jac R u = t • E t u + s • E s u := by
      rw [← (hM t ht).2.2.2, ← (hM s (Finset.mem_of_mem_erase hsT)).2.2.2, ← Matrix.mul_add, hE,
        mul_tan (jac_self hJ hR u)]
    rw [jac_comb hJ, kt_jac hJ hK hu, ← hE, hM']
    have : t • E t u + s • E s u - s • (E t u + E s u) = (t - s) • E t u := by
      rw [smul_add, sub_smul]; abel
    rw [this, smul_smul, inv_mul_cancel₀ hst, one_smul]

/-- Peeling: a quadratic eigenprojection E t0 is moved to the eigenvalue d. -/
lemma peel (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    {R S X : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ} {t0 d : ℝ} (h0 : t0 ∈ σ) (hd : d ∈ σ) (hd0 : d ≠ t0)
    (hS : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → Jac S u = E t0 u)
    (hX : X = fun i j k l => 1 * (R i j k l - (t0 - d) * S i j k l))
    (hD : (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        Jac R u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)) :
    ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ.erase t0, (if t = d then E d u + E t0 u else E t u).transpose =
          (if t = d then E d u + E t0 u else E t u) ∧
        (if t = d then E d u + E t0 u else E t u) * (if t = d then E d u + E t0 u else E t u) =
          (if t = d then E d u + E t0 u else E t u) ∧
        (if t = d then E d u + E t0 u else E t u).trace =
          (((if t = d then m d + m t0 else m t) : ℕ) : ℝ) ∧
        Jac X u * (if t = d then E d u + E t0 u else E t u) =
          t • (if t = d then E d u + E t0 u else E t u)) ∧
      (∀ s ∈ σ.erase t0, ∀ t ∈ σ.erase t0, s ≠ t →
        (if s = d then E d u + E t0 u else E s u) * (if t = d then E d u + E t0 u else E t u) = 0) ∧
      ∑ t ∈ σ.erase t0, (if t = d then E d u + E t0 u else E t u) = 1 - Matrix.vecMulVec u u := by
  intro u hu
  obtain ⟨a, b, c⟩ := hD u hu
  have hJX : Jac X u = Jac R u - (t0 - d) • E t0 u := by
    rw [hX, jac_comb hJ, one_smul, hS u hu]
  have od := b d hd t0 h0 hd0
  have do' := b t0 h0 d hd hd0.symm
  have hdm : d ∈ σ.erase t0 := Finset.mem_erase.2 ⟨hd0, hd⟩
  refine ⟨fun t ht => ?_, fun s hs t ht hst => ?_, ?_⟩
  · have ht' := Finset.mem_of_mem_erase ht
    have htn := Finset.ne_of_mem_erase ht
    by_cases h : t = d
    · subst h
      simp only [if_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.transpose_add, (a t hd).1, (a t0 h0).1]
      · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, (a t hd).2.1, (a t0 h0).2.1, od, do']
        abel
      · rw [Matrix.trace_add, (a t hd).2.2.1, (a t0 h0).2.2.1]; push_cast; rfl
      · rw [hJX, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, (a t hd).2.2.2, (a t0 h0).2.2.2,
          Matrix.smul_mul, Matrix.smul_mul, do', (a t0 h0).2.1]
        module
    · simp only [if_neg h]
      refine ⟨(a t ht').1, (a t ht').2.1, (a t ht').2.2.1, ?_⟩
      rw [hJX, Matrix.sub_mul, (a t ht').2.2.2, Matrix.smul_mul, b t0 h0 t ht' (Ne.symm htn),
        smul_zero, sub_zero]
  · have ht' := Finset.mem_of_mem_erase ht
    have htn := Finset.ne_of_mem_erase ht
    have hs' := Finset.mem_of_mem_erase hs
    have hsn := Finset.ne_of_mem_erase hs
    by_cases h1 : s = d
    · subst h1
      rw [if_pos rfl, if_neg (Ne.symm hst), Matrix.add_mul, b s hs' t ht' hst,
        b t0 h0 t ht' (Ne.symm htn), add_zero]
    · by_cases h2 : t = d
      · subst h2
        rw [if_pos rfl, if_neg hst, Matrix.mul_add, b s hs' t ht' hst, b s hs' t0 h0 hsn, add_zero]
      · rw [if_neg h1, if_neg h2]; exact b s hs' t ht' hst
  · rw [← c, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hdm,
      ← Finset.add_sum_erase _ _ hdm, if_pos rfl]
    have : ∑ t ∈ (σ.erase t0).erase d, (if t = d then E d u + E t0 u else E t u) =
        ∑ t ∈ (σ.erase t0).erase d, E t u :=
      Finset.sum_congr rfl fun t ht => if_neg (Finset.ne_of_mem_erase ht)
    rw [this]; abel

/-- One quadratic eigenprojection for each spectral type with at least three eigenvalues gives all
the eigenprojections. -/
lemma induct (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    (hone : ∀ (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ), ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) → (∀ t ∈ σ, 1 ≤ m t) → (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        Jac R u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) → 3 ≤ σ.card → ∃ t ∈ σ, ∃ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → Jac S u = E t u) :
    ∀ (N : ℕ), ∀ (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ), σ.card = N → ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) → (∀ t ∈ σ, 1 ≤ m t) → (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        Jac R u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) → ∀ t ∈ σ, ∃ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → Jac S u = E t u := by
  intro N
  induction N with
  | zero =>
    intro R σ m E hN _ _ _ t ht
    rw [Finset.card_eq_zero.1 hN] at ht
    simp at ht
  | succ N ih =>
    intro R σ m E hN hR hm hD t ht
    by_cases hc : σ.card ≤ 2
    · exact two hJ hR hD hc t ht
    obtain ⟨t0, h0, S, hS, hSE⟩ := hone R σ m E hR hm hD (by omega)
    by_cases htt : t = t0
    · subst htt; exact ⟨S, hS, hSE⟩
    have hex : ((σ.erase t0).erase t).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨htt, ht⟩),
        Finset.card_erase_of_mem h0]
      omega
    obtain ⟨d, hd⟩ := hex
    have hdt : d ≠ t := Finset.ne_of_mem_erase hd
    have hd1 := Finset.mem_of_mem_erase hd
    have hd0 : d ≠ t0 := Finset.ne_of_mem_erase hd1
    have hds := Finset.mem_of_mem_erase hd1
    obtain ⟨S', hS', hSE'⟩ := ih (fun i j k l => 1 * (R i j k l - (t0 - d) * S i j k l)) (σ.erase t0)
      (fun t => if t = d then m d + m t0 else m t)
      (fun t u => if t = d then E d u + E t0 u else E t u)
      (by rw [Finset.card_erase_of_mem h0]; omega)
      (curv_comb hR hS 1 (t0 - d) (fun _ _ _ _ => rfl))
      (fun s hs => by
        have := hm d hds
        have := hm s (Finset.mem_of_mem_erase hs)
        split_ifs <;> omega)
      (peel hJ h0 hds hd0 hSE rfl hD) t (Finset.mem_erase.2 ⟨htt, ht⟩)
    refine ⟨S', hS', fun u hu => ?_⟩
    rw [hSE' u hu]
    exact if_neg (Ne.symm hdt)

lemma tangent_symm (u : Fin 8 → ℝ) :
    (1 - Matrix.vecMulVec u u : Matrix (Fin 8) (Fin 8) ℝ).transpose = 1 - Matrix.vecMulVec u u := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.one_apply, mul_comm, eq_comm]

/-- Symmetry and orthogonality of tangent eigenprojections. -/
lemma spec_extra {A : Matrix (Fin 8) (Fin 8) ℝ} (hA : A.transpose = A) {u : Fin 8 → ℝ}
    (hu : ∑ i, u i * u i = 1) (hAu : A.mulVec u = 0) (F : ℝ → Matrix (Fin 8) (Fin 8) ℝ)
    (h1 : ∀ t ∈ σ, A * F t = t • F t) (h2 : ∑ t ∈ σ, F t = 1 - Matrix.vecMulVec u u) :
    (∀ t ∈ σ, (F t).transpose = F t) ∧ ∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → F s * F t = 0 := by
  set T := (1 - Matrix.vecMulVec u u : Matrix (Fin 8) (Fin 8) ℝ) with hT
  have hTs : T.transpose = T := tangent_symm u
  have hAT : A * T = A := mul_tan hAu
  have hTA : T * A = A := by
    have := congrArg Matrix.transpose hAT
    rwa [Matrix.transpose_mul, hTs, hA] at this
  have hcomm : Commute A T := by rw [Commute, SemiconjBy, hAT, hTA]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Polynomial ℝ, ∀ t, g t = Lagrange.basis σ id t := ⟨_, fun _ => rfl⟩
  have hpow : ∀ s ∈ σ, ∀ q : Polynomial ℝ, Polynomial.aeval A q * F s = q.eval s • F s := by
    intro s hs q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.add_mul, hp, hq, Polynomial.eval_add, add_smul]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.smul_mul, mul_smul]
      congr 1
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, h1 s hs, smul_smul, pow_succ]
  have hev : ∀ s ∈ σ, ∀ t ∈ σ, Polynomial.aeval A (g t) * F s = if s = t then F s else 0 := by
    intro s hs t ht
    rw [hpow s hs, hg]
    split_ifs with h
    · subst h
      rw [show (Lagrange.basis σ id s).eval s = 1 from
        Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hs, one_smul]
    · rw [show (Lagrange.basis σ id t).eval s = 0 from
        Lagrange.eval_basis_of_ne (v := id) (Ne.symm h) hs, zero_smul]
  have hF : ∀ t ∈ σ, Polynomial.aeval A (g t) * T = F t := by
    intro t ht
    rw [← h2, Finset.mul_sum, Finset.sum_congr rfl fun s hs => hev s hs t ht,
      Finset.sum_ite_eq' σ t, if_pos ht]
  have hGs : ∀ q : Polynomial ℝ, (Polynomial.aeval A q).transpose = Polynomial.aeval A q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.transpose_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.transpose_smul, Matrix.transpose_pow, hA]
  have hGT : ∀ q : Polynomial ℝ, T * Polynomial.aeval A q = Polynomial.aeval A q * T := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      exact ((hcomm.pow_left n).eq).symm
  have hTT : T * T = T := by
    have huu : dotProduct u u = 1 := hu
    have : Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
      rw [Matrix.vecMulVec_mul_vecMulVec, huu, one_smul]
    rw [hT, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, this]; simp
  refine ⟨fun t ht => ?_, fun s hs t ht hst => ?_⟩
  · rw [← hF t ht, Matrix.transpose_mul, hTs, hGs, hGT]
  · have hTF : T * F t = F t := by
      conv_lhs => rw [← hF t ht]
      rw [← Matrix.mul_assoc, hGT, Matrix.mul_assoc, hTT, hF t ht]
    rw [← hF s hs, Matrix.mul_assoc, hTF, hev t ht s hs, if_neg (Ne.symm hst)]

end Tools

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro hH1 hH2 hH3 hH4 R P hR hP _ t ht
  obtain ⟨Jac, hJ⟩ : ∃ Jac : (Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) → (Fin 8 → ℝ) →
      Matrix (Fin 8) (Fin 8) ℝ, ∀ S u, Jac S u =
        Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l := ⟨_, fun _ _ => rfl⟩
  have hone : ∀ (R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ), ((∀ i j k l, R i j k l = -R j i k l) ∧
      (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) → (∀ t ∈ σ, 1 ≤ m t) → (∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        Jac R u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) → 3 ≤ σ.card → ∃ t ∈ σ, ∃ S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0)) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → Jac S u = E t u := by
    simp only [hJ]
    intro R σ m E hR hm hD hc
    rcases Nat.lt_or_ge 3 σ.card with h4 | h3
    · obtain ⟨t, ht, _, h⟩ := hH4 R σ m E hR hm hD h4
      exact ⟨t, ht, h⟩
    have h3' : σ.card = 3 := le_antisymm h3 hc
    by_cases h1 : ∃ t ∈ σ, m t = 1
    · obtain ⟨t, ht, hmt⟩ := h1
      by_cases he : (∀ s ∈ σ, s ≤ t) ∨ (∀ s ∈ σ, t ≤ s)
      · exact ⟨t, ht, hH1 R σ m E hR hm hD h3' t ht hmt he⟩
      · exact ⟨t, ht, hH2 R σ m E hR hm hD h3' t ht hmt he⟩
    · refine hH3 R σ m E hR hm hD h3' fun t ht => ?_
      have := hm t ht
      have : m t ≠ 1 := fun h => h1 ⟨t, ht, h⟩
      omega
  simp only [← hJ] at hP ⊢
  have hspec : ∀ u : Fin 8 → ℝ, ∃ F : ℝ → Matrix (Fin 8) (Fin 8) ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ (P.roots.erase 0).toFinset, F t * F t = F t ∧
        (F t).trace = ((P.roots.erase 0).count t : ℝ) ∧ Jac R u * F t = t • F t) ∧
      ∑ t ∈ (P.roots.erase 0).toFinset, F t = 1 - Matrix.vecMulVec u u := by
    intro u
    by_cases hu : ∑ i, u i * u i = 1
    · obtain ⟨F, hF⟩ := tan_spec (jac_symm hJ hR u) hu (jac_self hJ hR u)
      rw [hP u hu] at hF
      exact ⟨F, fun _ => hF⟩
    · exact ⟨fun _ => 0, fun h => absurd h hu⟩
  choose F hF using hspec
  obtain ⟨S, hS, hSE⟩ := induct hJ hone _ R (P.roots.erase 0).toFinset
    (fun t => (P.roots.erase 0).count t) (fun t u => F u t) rfl hR
    (fun t ht => Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 ht))
    (fun u hu => by
      obtain ⟨a, c⟩ := hF u hu
      obtain ⟨x, y⟩ := spec_extra (jac_symm hJ hR u) hu (jac_self hJ hR u) (F u)
        (fun t ht => (a t ht).2.2) c
      exact ⟨fun t ht => ⟨x t ht, (a t ht).1, (a t ht).2.1, (a t ht).2.2⟩, y, c⟩) t ht
  refine ⟨S, hS, fun u hu => ?_⟩
  obtain ⟨a, _⟩ := hF u hu
  rw [hSE u hu]
  exact a t ht

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
