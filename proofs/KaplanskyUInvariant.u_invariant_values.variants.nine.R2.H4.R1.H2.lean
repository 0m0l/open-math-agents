import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H4_R1
import Mathlib

/-!
# Bivectors of a diagonal nine-dimensional form

Moving the last basis vector past an orthogonal one introduces a minus sign.
Its square then contributes the ninth diagonal coefficient.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H4_R1.H2 := by
  intro R _ a
  classical
  let F := QuadraticMap.weightedSumSquares R a
  let e (i : Fin 9) : Fin 9 → R := Pi.single i 1
  let v (i : Fin 9) := CliffordAlgebra.ι F (e i)
  have diagonal (i : Fin 9) : F (e i) = a i := by
    rw [QuadraticMap.weightedSumSquares_apply, Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji
      simp [e, Pi.single_eq_of_ne hji]
    · simp
  have orthogonal {i j : Fin 9} (hij : i ≠ j) : F.IsOrtho (e i) (e j) := by
    rw [QuadraticMap.isOrtho_def]
    simp only [F, QuadraticMap.weightedSumSquares_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = i
    · subst k
      simp [e, Pi.single_eq_of_ne hij]
    · simp [e, Pi.single_eq_of_ne hk]
  have square (i : Fin 9) : v i * v i = algebraMap R _ (a i) :=
    (CliffordAlgebra.ι_sq_scalar F (e i)).trans (congrArg _ (diagonal i))
  let t := Fin.last 8
  let g (i : Fin 8) : CliffordAlgebra.even F :=
    ⟨v i.castSucc * v t, CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero F _ _⟩
  have product (i j : Fin 8) :
      (g i : CliffordAlgebra F) * g j =
        -((v i.castSucc * v j.castSucc) * algebraMap R _ (a t)) := by
    change (v i.castSucc * v t) * (v j.castSucc * v t) = _
    rw [CliffordAlgebra.mul_ι_mul_ι_mul_comm_of_isOrtho _
      (orthogonal (Fin.castSucc_ne_last j).symm) _]
    rw [mul_assoc, square t, mul_assoc]
  refine ⟨g, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    change (g i : CliffordAlgebra F) * g i = algebraMap R _ (-(a i.castSucc * a t))
    rw [product, square, map_neg, map_mul]
  · intro i j hij
    apply Subtype.ext
    change (g i : CliffordAlgebra F) * g j = -((g j : CliffordAlgebra F) * g i)
    have h : v i.castSucc * v j.castSucc = -(v j.castSucc * v i.castSucc) :=
      CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (orthogonal ((Fin.castSucc_injective 8).ne hij))
    rw [product, product, h, neg_mul, neg_neg]
