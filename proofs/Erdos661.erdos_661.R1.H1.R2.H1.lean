import OMAReductions.R_Erdos661_erdos_661_R1_H1_R2

-- Step Erdos661.erdos_661.R1.H1.R2.H1: hypothesis H1 of reduction Erdos661.erdos_661.R1.H1.R2
-- Credit: @Stewasev
-- H1 := ∀ (E : Type) [Fintype E] (d : ℕ) (r w : E → ℝ), (∀ e, 0 ≤ w e) →     (Matrix.of fun i j : Fin (d+1) =>       ∑ e, w e * r e ^ (i.val + j.val)).det = 0 →     ∃ D : Finset ℝ, D.card ≤ d ∧ ∀ e, 0 < w e → r e ∈ D

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R2.H1 := by
  intro E _ d r w hw hdet
  classical
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j : Fin (d + 1) => ∑ e : E, w e * r e ^ (i.val + j.val)
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hquad : dotProduct v (M.mulVec v) = 0 := by
    rw [hv_mul, dotProduct_zero]
  have hquad_eq :
      dotProduct v (M.mulVec v) =
        ∑ e : E, w e * (∑ i : Fin (d + 1), v i * r e ^ i.val) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply]
    have h1 :
        ∑ i : Fin (d + 1), v i * ∑ j : Fin (d + 1), (∑ e : E, w e * r e ^ (i.val + j.val)) * v j =
          ∑ e : E, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            w e * ((v i * r e ^ i.val) * (v j * r e ^ j.val)) := by
      calc
        ∑ i : Fin (d + 1), v i * ∑ j : Fin (d + 1), (∑ e : E, w e * r e ^ (i.val + j.val)) * v j
            = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ e : E,
                v i * ((w e * r e ^ (i.val + j.val)) * v j) := by
              congr 1; ext i
              rw [Finset.mul_sum]
              congr 1; ext j
              rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i : Fin (d + 1), ∑ e : E, ∑ j : Fin (d + 1),
              v i * ((w e * r e ^ (i.val + j.val)) * v j) := by
              congr 1; ext i
              exact Finset.sum_comm
        _ = ∑ e : E, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
              v i * ((w e * r e ^ (i.val + j.val)) * v j) := Finset.sum_comm
        _ = ∑ e : E, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
              w e * ((v i * r e ^ i.val) * (v j * r e ^ j.val)) := by
              congr 1; ext e; congr 1; ext i; congr 1; ext j
              rw [pow_add]; ring
    rw [h1]
    congr 1; ext e
    simp_rw [← Finset.mul_sum]
    rw [sq, Finset.sum_mul]
  rw [hquad_eq] at hquad
  have hterm_zero :
      ∀ e : E, w e * (∑ i : Fin (d + 1), v i * r e ^ i.val) ^ 2 = 0 := by
    have hnonneg : ∀ e ∈ (Finset.univ : Finset E),
        0 ≤ w e * (∑ i : Fin (d + 1), v i * r e ^ i.val) ^ 2 :=
      fun e _ => mul_nonneg (hw e) (sq_nonneg _)
    intro e
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hquad e (Finset.mem_univ e)
  set P : Polynomial ℝ := ∑ i : Fin (d + 1), Polynomial.C (v i) * Polynomial.X ^ i.val
  have hP_eval : ∀ x : ℝ, P.eval x = ∑ i : Fin (d + 1), v i * x ^ i.val := by
    intro x
    simp [P, Polynomial.eval_finsetSum]
  have hP_coeff : ∀ i : Fin (d + 1), P.coeff i.val = v i := by
    intro i
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
      simp [hne]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hv_ne
    funext i
    have := hP_coeff i
    rw [hP0, Polynomial.coeff_zero] at this
    exact this.symm
  have hP_deg : P.natDegree ≤ d := by
    exact Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le (v i) i.val).trans (Nat.lt_succ_iff.mp i.isLt))
  refine ⟨P.roots.toFinset, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)
  · intro e hwe
    have h0 := hterm_zero e
    have hsq0 : (∑ i : Fin (d + 1), v i * r e ^ i.val) ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (ne_of_gt hwe)
    have hev0 : P.eval (r e) = 0 := by
      rw [hP_eval]
      exact sq_eq_zero_iff.mp hsq0
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hev0)
