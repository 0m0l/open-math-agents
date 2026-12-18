import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1
import Mathlib

-- Entrywise matrix product as the double sum against the matrix-multiplication tensor.

namespace OMA.P_MM4R1H1


theorem mm_sum {R : Type*} [CommSemiring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R)
    (i k : Fin n) :
    (A * B) i k = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      (if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then (1 : R) else 0) * (A p.1 p.2 * B q.1 q.2) := by
  rw [Matrix.mul_apply]
  have hq : ∀ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      (if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then (1 : R) else 0) * (A p.1 p.2 * B q.1 q.2) =
      if i = p.1 then A p.1 p.2 * B p.2 k else 0 := by
    intro p
    rw [Finset.sum_eq_single (p.2, k)]
    · by_cases h : i = p.1 <;> simp [h]
    · intro q _ hq
      have hn : ¬ (p.2 = q.1 ∧ q.2 = k ∧ i = p.1) := by
        rintro ⟨h1, h2, -⟩
        exact hq (Prod.ext h1.symm h2)
      simp [hn]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun p _ => hq p, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem h1q : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1.H1 := fun _ A B i k => mm_sum A B i k

end OMA.P_MM4R1H1

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1.H1 := OMA.P_MM4R1H1.h1q
