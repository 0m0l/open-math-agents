import OMAStatements.S_mo_436713
import Mathlib

open Matrix Kronecker in
theorem OMA.mo436713_up {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (hM : BlockTriangular M id)
    (hN : BlockTriangular N id) (j : Fin n) : (M * N) j j = M j j * N j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hM h, zero_mul]
    · rw [hN h, mul_zero]
  · simp

open Matrix Kronecker in
theorem OMA.mo436713_word {m n : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i, BlockTriangular (B i) id ∧ ∀ j, 0 ≤ B i j j) :
    ∀ w : List (Fin m), BlockTriangular (w.map B).prod id ∧ ∀ j, 0 ≤ (w.map B).prod j j := by
  intro w
  induction w with
  | nil => exact ⟨blockTriangular_one, fun j => by simp⟩
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    refine ⟨(hB a).1.mul ih.1, fun j => ?_⟩
    rw [OMA.mo436713_up _ _ (hB a).1 ih.1]
    exact mul_nonneg ((hB a).2 j) (ih.2 j)

open Matrix Kronecker in
theorem OMA.mo436713_kr {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    ∀ w : List (Fin m), (w.map fun i => A i ⊗ₖ (A i).map star).prod =
      (w.map A).prod ⊗ₖ ((w.map A).prod).map star := by
  intro w
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ih, ← mul_kronecker_mul]
    congr 1
    have := Matrix.map_mul (L := A a) (M := (w.map A).prod) (f := starRingEnd ℂ)
    simpa using this.symm

open Matrix Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_436713.main := by
  refine ⟨?_, ?_⟩
  · intro m n A P hP w
    have hconj : ∀ w : List (Fin m), (w.map (fun i => (P : Matrix (Fin n) (Fin n) ℝ) * A i *
        (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ))).prod =
        (P : Matrix (Fin n) (Fin n) ℝ) * (w.map A).prod * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) := by
      intro w
      induction w with
      | nil => simp
      | cons a w ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ), ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.one_mul]
    have h := OMA.mo436713_word _ hP w
    rw [hconj] at h
    have ht : ((w.map A).prod).trace = ((P : Matrix (Fin n) (Fin n) ℝ) * (w.map A).prod *
        (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)).trace := by
      rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [ht, Matrix.trace]
    exact Finset.sum_nonneg fun j _ => h.2 j
  · intro m n A w
    simp only
    rw [OMA.mo436713_kr, Matrix.trace_kronecker]
    set B := (w.map A).prod
    have : (B.map star).trace = star B.trace := by
      simp [Matrix.trace, Matrix.map_apply]
    rw [this]
    have e : B.trace * star B.trace = ((Complex.normSq B.trace : ℝ) : ℂ) := by
      show B.trace * (starRingEnd ℂ) B.trace = _
      rw [Complex.mul_conj]
    rw [e]
    simp [Complex.normSq_nonneg]
