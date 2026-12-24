import OMAStatements.S_mo_88159
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Real.Basic

open OMA.S_mo_88159

private lemma pderiv_orthAct {k : ℕ} (Q : Matrix.orthogonalGroup (Fin k) ℝ) (j : Fin k)
    (P : MvPolynomial (Fin k) ℝ) :
    MvPolynomial.pderiv j (orthAct Q P) =
      ∑ r : Fin k, MvPolynomial.C (Q.1 r j) * orthAct Q (MvPolynomial.pderiv r P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [orthAct]
  | add P₁ P₂ h₁ h₂ =>
    have hadd : ∀ A B, orthAct Q (A + B) = orthAct Q A + orthAct Q B := fun A B => map_add _ A B
    simp only [hadd, map_add, h₁, h₂, mul_add, Finset.sum_add_distrib]
  | mul_X P m hP =>
    have hX : MvPolynomial.pderiv j (orthAct Q (MvPolynomial.X m)) = MvPolynomial.C (Q.1 m j) := by
      simp only [orthAct, MvPolynomial.aeval_X, map_sum, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_X, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : orthAct Q (P * MvPolynomial.X m) = orthAct Q P * orthAct Q (MvPolynomial.X m) := by
      simp [orthAct]
    rw [h1, MvPolynomial.pderiv_mul, hP, hX]
    have h2 : ∀ r : Fin k, MvPolynomial.pderiv r (P * MvPolynomial.X m) =
        MvPolynomial.pderiv r P * MvPolynomial.X m + P * (if r = m then 1 else 0) := by
      intro r
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hrm : r = m
      · subst hrm; simp
      · simp [hrm, Ne.symm hrm]
    simp_rw [h2]
    have hsplit : ∀ r : Fin k, MvPolynomial.C (Q.1 r j) *
        orthAct Q (MvPolynomial.pderiv r P * MvPolynomial.X m +
          P * (if r = m then 1 else 0)) =
        MvPolynomial.C (Q.1 r j) * orthAct Q (MvPolynomial.pderiv r P) *
          orthAct Q (MvPolynomial.X m) +
        MvPolynomial.C (Q.1 r j) * orthAct Q P *
          (if r = m then 1 else 0) := by
      intro r
      by_cases hrm : r = m <;> simp [orthAct, hrm, mul_add, mul_assoc]
    symm
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_eq_single m]
    · simp [mul_comm]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem OMA.solution : type_of% @OMA.S_mo_88159.main := by
  intro k Q P
  unfold laplacian
  have hQ : Q.1 * Q.1.transpose = 1 := Q.2.2
  have hstep : ∀ j : Fin k,
      MvPolynomial.pderiv j (MvPolynomial.pderiv j (orthAct Q P)) =
        ∑ r : Fin k, ∑ s : Fin k,
          MvPolynomial.C (Q.1 r j * Q.1 s j) *
            orthAct Q (MvPolynomial.pderiv s (MvPolynomial.pderiv r P)) := by
    intro j
    rw [pderiv_orthAct Q j P, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      pderiv_orthAct Q j (MvPolynomial.pderiv r P), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← map_mul]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hswap : ∀ r : Fin k,
      ∑ j : Fin k, ∑ s : Fin k,
        MvPolynomial.C (Q.1 r j * Q.1 s j) *
          orthAct Q (MvPolynomial.pderiv s (MvPolynomial.pderiv r P)) =
      ∑ s : Fin k,
        MvPolynomial.C (∑ j : Fin k, Q.1 r j * Q.1 s j) *
          orthAct Q (MvPolynomial.pderiv s (MvPolynomial.pderiv r P)) := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sum, Finset.sum_mul]
  simp_rw [hswap]
  have hmap : orthAct Q (∑ r : Fin k, MvPolynomial.pderiv r (MvPolynomial.pderiv r P)) =
      ∑ r : Fin k, orthAct Q (MvPolynomial.pderiv r (MvPolynomial.pderiv r P)) := by
    simp [orthAct]
  rw [hmap]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · have hrr : ∑ j : Fin k, Q.1 r j * Q.1 r j = 1 := by
      have h := congrFun (congrFun hQ r) r
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    rw [hrr, map_one, one_mul]
  · intro s _ hsr
    have hrs : ∑ j : Fin k, Q.1 r j * Q.1 s j = 0 := by
      have h := congrFun (congrFun hQ r) s
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hsr.symm] using h
    rw [hrs, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
