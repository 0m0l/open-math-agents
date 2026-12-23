import OMAStatements.S_mo_512916
import Mathlib.Analysis.Matrix.Order

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_512916_R1

open OMA.S_mo_512916 (Choi IsPPTChannel composeChoi OutputTwoExtendible)
open scoped ComplexOrder Kronecker

/-- Complete dephasing followed by any completely positive trace-preserving channel. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P Q : Choi n),
    (∀ i j k l : Fin n, P (i, k) (j, l) =
      if i = j ∧ k = i ∧ l = j then 1 else 0) →
    Q.PosSemidef →
    (∀ i : Fin n, (∑ b : Fin n, Q (i, b) (i, b)) = 1) →
    OutputTwoExtendible (composeChoi Q P)

/-- The complementary case: the first PPT channel is not complete dephasing. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ P Q : Choi n,
    (¬ ∀ i j k l : Fin n, P (i, k) (j, l) =
      if i = j ∧ k = i ∧ l = j then 1 else 0) →
    IsPPTChannel P → IsPPTChannel Q → OutputTwoExtendible (composeChoi Q P)

lemma dephasing_case : H1 := by
  intro n P Q hP hQ htr
  let σ (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
    Q.submatrix (fun b => (i, b)) (fun b => (i, b))
  have hσ (i : Fin n) : (σ i).PosSemidef := hQ.submatrix _
  let D (k : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => if i = k then 1 else 0)
  let T (k : Fin n) : Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℂ :=
    D k ⊗ₖ (σ k ⊗ₖ σ k)
  have hD (k : Fin n) : (D k).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases h : i = k <;> simp [h]
  have hT (k : Fin n) : (T k).PosSemidef :=
    (hD k).kronecker ((hσ k).kronecker (hσ k))
  let E := ∑ k : Fin n, T k
  have hE (i b r j c s : Fin n) : E (i, b, r) (j, c, s) =
      if i = j then σ i b c * σ i r s else 0 := by
    by_cases h : i = j
    · subst j
      simp [E, Matrix.sum_apply, T, D, ite_mul, eq_comm]
    · simp [E, Matrix.sum_apply, T, D, h]
  refine ⟨E, Matrix.posSemidef_sum _ (fun k _ => hT k), ?_, ?_⟩
  · intro i b r j c s
    rw [hE, hE]
    simp only [mul_comm (σ i b c) (σ i r s)]
  · intro i b j c
    simp only [hE, composeChoi, hP]
    by_cases h : i = j
    · subst j
      simp only [true_and, if_true, ← Finset.mul_sum, σ, Matrix.submatrix_apply, htr,
        mul_one, ite_mul, one_mul, zero_mul]
      symm
      calc
        _ = ∑ k : Fin n, (if k = i then Q (k, b) (i, c) else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : k = i <;> simp [hk, eq_comm]
        _ = _ := by simp [eq_comm]
    · simp [h]

theorem main : H1 → H2 → type_of% @OMA.S_mo_512916.main := by
  intro h1 h2 n hn P Q hP hQ
  by_cases hd : ∀ i j k l : Fin n, P (i, k) (j, l) =
      if i = j ∧ k = i ∧ l = j then 1 else 0
  · exact h1 n P Q hd hQ.1 (fun i => by simpa using hQ.2.2 i i)
  · exact h2 n hn P Q hd hP hQ

end OMA.R_mo_512916_R1
