import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1

/-!
# Eliminating the 752 output coefficients of the rank-47 Brent equations

Each column of A is a product of two input forms. A row is indexed by
((a,b),(c,d)). The target T has a unit in output column (d,a) when b = c
and is zero on the other rows. P selects the sixteen pivot rows ((a,0),(0,d)).
Thus P T = I. Subtracting the corresponding pivot from every row with b = c
gives B = (I - T P) A. No factorization or rank assumption on A is required.

H1 is a linear algebra criterion for reconstructing all the output columns.
H2 asks for two rational input families with a rank drop of exactly 16.
It only uses two matrices of size 256 by 47, with 1504 input coefficients
in total. The per-input equivalence below shows both necessity and sufficiency.
Finding the inputs is still open.
-/

namespace OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1

/-- A split injection T has all its columns in the image of A precisely
when projecting along T reduces the rank of A by the full width of T. -/
def H1 : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq K]
    (A : Matrix I J ℚ) (T : Matrix I K ℚ) (P : Matrix K I ℚ),
    P * T = 1 →
      (A.rank = ((1 - T * P) * A).rank + Fintype.card K ↔
        ∃ W : Matrix J K ℚ, A * W = T)

/-- Find the two input families. The sixteen pivot rows become zero in B. -/
def H2 : Prop :=
  ∃ u v : Fin 47 → Fin 4 → Fin 4 → ℚ,
    let A : Matrix ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) (Fin 47) ℚ :=
      Matrix.of fun p r => u r p.1.1 p.1.2 * v r p.2.1 p.2.2
    let B : Matrix ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) (Fin 47) ℚ :=
      Matrix.of fun p r => A p r -
        if p.1.2 = p.2.1 then A ((p.1.1, 0), (0, p.2.2)) r else 0
    A.rank = B.rank + 16

/-- The rank criterion eliminates the output for each fixed pair of inputs. -/
theorem rank_test_iff (criterion : H1) (u v : Fin 47 → Fin 4 → Fin 4 → ℚ) :
    (let A : Matrix ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) (Fin 47) ℚ :=
       Matrix.of fun p r => u r p.1.1 p.1.2 * v r p.2.1 p.2.2
     let B : Matrix ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) (Fin 47) ℚ :=
       Matrix.of fun p r => A p r -
         if p.1.2 = p.2.1 then A ((p.1.1, 0), (0, p.2.2)) r else 0
     A.rank = B.rank + 16) ↔
    ∃ w : Fin 47 → Fin 4 → Fin 4 → ℚ, ∀ a b c d e f : Fin 4,
      ∑ r : Fin 47, u r a b * v r c d * w r e f =
        (if b = c ∧ d = e ∧ f = a then 1 else 0) := by
  let A : Matrix ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) (Fin 47) ℚ :=
    Matrix.of fun p r => u r p.1.1 p.1.2 * v r p.2.1 p.2.2
  let B : Matrix ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) (Fin 47) ℚ :=
    Matrix.of fun p r => A p r -
      if p.1.2 = p.2.1 then A ((p.1.1, 0), (0, p.2.2)) r else 0
  let T : Matrix ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) (Fin 4 × Fin 4) ℚ :=
    Matrix.of fun p q =>
      if p.1.2 = p.2.1 ∧ p.2.2 = q.1 ∧ q.2 = p.1.1 then 1 else 0
  let P : Matrix (Fin 4 × Fin 4) ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) ℚ :=
    Matrix.of fun q p => if ((q.2, 0), (0, q.1)) = p then 1 else 0
  have split : P * T = 1 := by
    ext ⟨e, f⟩ ⟨g, h⟩
    simp only [Matrix.mul_apply, P, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [T, Matrix.one_apply, Prod.ext_iff, eq_comm]
  have projected : (1 - T * P) * A = B := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ r
    by_cases h : b = c
    · simp [Matrix.sub_apply, Matrix.mul_apply, P, T, B, h, ite_mul,
        Fintype.sum_prod_type, ite_and]
    · simp [Matrix.sub_apply, Matrix.mul_apply, T, B, h]
  have test := criterion _ _ _ A T P split
  rw [projected, show Fintype.card (Fin 4 × Fin 4) = 16 by decide] at test
  change (A.rank = B.rank + 16) ↔ _
  rw [test]
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨fun r e f => W r (e, f), ?_⟩
    intro a b c d e f
    exact congrArg (fun M => M ((a, b), (c, d)) (e, f)) hW
  · rintro ⟨w, hw⟩
    refine ⟨Matrix.of fun r q => w r q.1 q.2, ?_⟩
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨e, f⟩
    exact hw a b c d e f

theorem main : H1 → H2 → OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1.H2 := by
  intro criterion inputs
  obtain ⟨u, v, ranks⟩ := inputs
  obtain ⟨w, hw⟩ := (rank_test_iff criterion u v).mp ranks
  exact ⟨u, v, w, hw⟩

/-- The transformation preserves every solution of the original step. -/
theorem converse (criterion : H1) (solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1.H2) : H2 := by
  obtain ⟨u, v, w, hw⟩ := solution
  exact ⟨u, v, (rank_test_iff criterion u v).mpr ⟨w, hw⟩⟩

end OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1
