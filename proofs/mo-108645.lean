import OMAStatements.S_mo_108645
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

open OMA.S_mo_108645

theorem OMA.solution : type_of% @OMA.S_mo_108645.main := by
  intro n _ A
  dsimp only
  set M := Finset.sup' Finset.univ Finset.univ_nonempty (colNorm A)
  have hcol_le : ∀ j : Fin n, colNorm A j ≤ M := fun j =>
    Finset.le_sup' (colNorm A) (Finset.mem_univ j)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨j₀, _⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty)
    exact le_trans (Real.sqrt_nonneg _) (hcol_le j₀)
  constructor
  · intro x hx
    have htri : l2norm (A.mulVec x) ≤ ∑ j : Fin n, |x j| * colNorm A j := by
      simp only [colNorm, l2norm]
      rw [Real.sqrt_le_iff]
      refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      have hLHS : ∑ i : Fin n, (A.mulVec x i) ^ 2 =
          ∑ j : Fin n, ∑ k : Fin n, (x j * x k) * (∑ i : Fin n, A i j * A i k) := by
        simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hRHS : (∑ j : Fin n, |x j| * Real.sqrt (∑ i : Fin n, A i j ^ 2)) ^ 2 =
          ∑ j : Fin n, ∑ k : Fin n,
            (|x j| * |x k|) *
              (Real.sqrt (∑ i : Fin n, A i j ^ 2) * Real.sqrt (∑ i : Fin n, A i k ^ 2)) := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hLHS, hRHS]
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      have hcs : |∑ i : Fin n, A i j * A i k| ≤
          Real.sqrt (∑ i : Fin n, A i j ^ 2) * Real.sqrt (∑ i : Fin n, A i k ^ 2) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => A i j) (fun i => A i k))
      calc
        (x j * x k) * ∑ i : Fin n, A i j * A i k
            ≤ |(x j * x k) * ∑ i : Fin n, A i j * A i k| := le_abs_self _
        _ = (|x j| * |x k|) * |∑ i : Fin n, A i j * A i k| := by rw [abs_mul, abs_mul]
        _ ≤ (|x j| * |x k|) *
              (Real.sqrt (∑ i : Fin n, A i j ^ 2) * Real.sqrt (∑ i : Fin n, A i k ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    calc
      l2norm (A.mulVec x) ≤ ∑ j : Fin n, |x j| * colNorm A j := htri
      _ ≤ ∑ j : Fin n, |x j| * M :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol_le j) (abs_nonneg _)
      _ = l1norm x * M := by rw [← Finset.sum_mul]; rfl
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hx hM_nonneg
      _ = M := one_mul M
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (colNorm A)
    refine ⟨Pi.single j₀ (1 : ℝ), ?_, ?_⟩
    · unfold l1norm
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h
        exact absurd (Finset.mem_univ j₀) h
    · rw [show M = colNorm A j₀ from hj₀]
      unfold colNorm l2norm
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h
        exact absurd (Finset.mem_univ j₀) h
