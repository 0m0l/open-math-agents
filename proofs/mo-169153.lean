import OMAStatements.S_mo_169153

theorem OMA.solution : type_of% @OMA.S_mo_169153.main := by
  intro E _ _ _ D k M_D M_E A C hd hD hE hC
  have decomp (u : D) :
      A u = ∑ i : Fin k, ∑ j : Fin k, M_E i (A (M_D j u)) := by
    calc
      A u = ∑ i : Fin k, M_E i (A u) := (hE _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← map_sum, ← map_sum, hD]
  let K := ∑ i : Fin k, ∑ j : Fin k, C i j
  have bound (u : D) : ‖A u‖ ≤ K * ‖(u : E)‖ := by
    rw [decomp]
    unfold K
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hC i j u)
  have dense : DenseRange D.subtype := hd.denseRange_val
  let B := A.extendOfNorm D.subtype
  have agree (u : D) : B u = A u :=
    A.extendOfNorm_eq dense ⟨K, bound⟩ u
  refine ⟨decomp, bound, B, ⟨agree, ?_⟩, ?_⟩
  · intro x
    refine dense.induction_on x (isClosed_le B.continuous.norm
      (continuous_const.mul continuous_norm)) ?_
    intro u
    change ‖B u‖ ≤ K * ‖(u : E)‖
    rw [agree]
    exact bound u
  · intro F hF
    apply ContinuousLinearMap.ext
    intro x
    exact dense.induction_on x (isClosed_eq F.continuous B.continuous)
      (fun u => (hF.1 u).trans (agree u).symm)
