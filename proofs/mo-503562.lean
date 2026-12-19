import OMAStatements.S_mo_503562

open MvPolynomial OMA.S_mo_503562
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_503562.main := by
  classical
  intro n q A hA _ _
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin q) ℤ) := fun i j => ∏ k ∈ A j \ A i, X k
  have hm : unionMatrix A = Matrix.of fun i j => (∏ k ∈ A i, X k) * B i j := Matrix.ext fun i j => by
    dsimp [unionMatrix, B]; rw [mul_comm, ← Finset.union_sdiff_left, Finset.prod_sdiff Finset.subset_union_left]
  have hc1 : constantCoeff B.det = 1 := by
    have ent (i j : Fin n) : (constantCoeff.mapMatrix B) i j = if A j ⊆ A i then 1 else 0 := by
      change constantCoeff (B i j) = _; dsimp [B]; rw [map_prod]
      by_cases h : A j ⊆ A i
      · simp [h, Finset.sdiff_eq_empty_iff_subset.2 h]
      · obtain ⟨k, hj, hi⟩ := Finset.not_subset.1 h
        rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨hj, hi⟩) (by simp)
    rw [RingHom.map_det, Matrix.det_apply, Finset.sum_eq_single 1]
    · simp [ent]
    · intro σ _ hσ
      obtain ⟨i, hi⟩ : ∃ i, ¬ A i ⊆ A (σ i) := not_forall.1 fun hall => hσ <| Equiv.ext fun j => by
        have hc := (Finset.sum_eq_sum_iff_of_le fun i _ => Finset.card_le_card (hall i)).1
          (Equiv.sum_comp σ fun i => (A i).card).symm j (Finset.mem_univ j)
        exact hA (Finset.eq_of_subset_of_card_le (hall j) hc.ge).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ent, hi]), smul_zero]
    · simp
  refine ⟨B.det, ?_, fun k ⟨P, hp⟩ => by simpa [hp] using hc1.symm⟩
  rw [hm, Matrix.det_mul_column, mul_comm]; congr 1
  simp_rw [← Finset.prod_ite_mem_eq (f := (X : Fin q → MvPolynomial (Fin q) ℤ))]
  rw [Finset.prod_comm]; simp [Finset.prod_ite, frequency]
