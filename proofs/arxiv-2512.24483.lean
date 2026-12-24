import OMAStatements.S_arxiv_2512_24483
import Mathlib

namespace OMA.W2294

open OMA.S_arxiv_2512_24483

lemma lprod_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ℕ → Matrix ι ι ℝ) :
    ∀ s : ℕ, (∀ r < s, ∀ i j, 0 ≤ A r i j) → ∀ i j, 0 ≤ lprod A s i j
  | 0, _, i, j => by
    simp only [lprod, Matrix.one_apply]; split_ifs <;> norm_num
  | s + 1, h, i, j => by
    simp only [lprod, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (h s (by omega) i k) (lprod_nonneg A s (fun r hr => h r (by omega)) k j)

lemma lprod_rowsum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ℕ → Matrix ι ι ℝ) :
    ∀ s : ℕ, (∀ r < s, ∀ i, ∑ j, A r i j = 1) → ∀ i, ∑ j, lprod A s i j = 1
  | 0, _, i => by
    simp [lprod, Matrix.one_apply]
  | s + 1, h, i => by
    simp only [lprod, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun k _ => by
      rw [lprod_rowsum A s (fun r hr => h r (by omega)) k, mul_one])]
    exact h s (by omega) i

lemma part1 (n : ℕ) (ℓ : Fin n) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ∀ s : ℕ, (∀ r < s, ∀ i j, 0 ≤ A r i j) →
      ∀ i j, 0 ≤ lprod (fun r => del ℓ (A r)) s i j ∧
        lprod (fun r => del ℓ (A r)) s i j ≤ del ℓ (lprod A s) i j
  | 0, _, i, j => by
    simp only [lprod, del, Matrix.submatrix_apply, Matrix.one_apply, Subtype.ext_iff]
    split_ifs <;> norm_num
  | s + 1, h, i, j => by
    have ih := part1 n ℓ A s (fun r hr => h r (by omega))
    refine ⟨lprod_nonneg (fun r => del ℓ (A r)) (s + 1) (fun r hr i j => h r hr i.1 j.1) i j, ?_⟩
    simp only [lprod, del, Matrix.submatrix_apply, Matrix.mul_apply]
    calc ∑ k : {i : Fin n // i ≠ ℓ}, A s i.1 k.1 * lprod (fun r => del ℓ (A r)) s k j
        ≤ ∑ k : {i : Fin n // i ≠ ℓ}, A s i.1 k.1 * lprod A s k.1 j.1 := by
          apply Finset.sum_le_sum
          intro k _
          exact mul_le_mul_of_nonneg_left (ih k j).2 (h s (by omega) _ _)
      _ ≤ ∑ k, A s i.1 k * lprod A s k j.1 := by
          rw [Fintype.sum_eq_add_sum_subtype_ne _ ℓ]
          have : 0 ≤ A s i.1 ℓ * lprod A s ℓ j.1 :=
            mul_nonneg (h s (by omega) _ _) (lprod_nonneg A s (fun r hr => h r (by omega)) _ _)
          linarith

theorem aux : type_of% @OMA.S_arxiv_2512_24483.main := by
  intro n ℓ A
  refine ⟨part1 n ℓ A, ?_⟩
  intro B η hnn hrow hη i
  have p1 := part1 n ℓ A B hnn
  have hrs := lprod_rowsum A B hrow i.1
  rw [Fintype.sum_eq_add_sum_subtype_ne _ ℓ] at hrs
  have : ∑ j, |lprod (fun r => del ℓ (A r)) B i j| ≤
      ∑ j : {j : Fin n // j ≠ ℓ}, lprod A B i.1 j.1 := by
    apply Finset.sum_le_sum
    intro j _
    rw [abs_of_nonneg (p1 i j).1]
    exact (p1 i j).2
  have := hη i.1 ℓ
  linarith

end OMA.W2294

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24483.main := OMA.W2294.aux
