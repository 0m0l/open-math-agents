import OMAStatements.S_mo_264038

theorem OMA.solution : type_of% @OMA.S_mo_264038.main := by
  refine ⟨?_, ?_, ?_, (Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩
  · intro r hr d hd
    dsimp only
    have hle := fun i => Finset.le_sup' d (Finset.mem_univ i)
    exact ⟨Finset.sup'_le _ _ fun i _ => Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (f := fun i => d i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)),
      Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => hd i,
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hd i⟩,
      (Real.le_sqrt_of_sq_le (by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d))).trans_eq (Real.sqrt_mul r.cast_nonneg _),
      Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) ((hd ⟨0, hr⟩).trans (hle _)), by
        simpa [mul_pow] using Finset.sum_le_card_nsmul Finset.univ (fun i => d i ^ 2) _ fun i _ => pow_le_pow_left₀ (hd i) (hle i) 2⟩,
      by simpa using Finset.sum_le_card_nsmul Finset.univ d _ fun i _ => hle i⟩
  · intro r X _ D1
    exact ⟨fun x y => Finset.sum_nonneg fun i _ => dist_nonneg,
      fun x y => by simp [D1, Finset.sum_eq_zero_iff_of_nonneg, dist_nonneg, funext_iff],
      fun x y => by simp only [D1, dist_comm],
      fun x y z => (Finset.sum_le_sum fun i _ => dist_triangle _ (y i) _).trans_eq
        Finset.sum_add_distrib⟩
  · intro r hr X _ hne DInf
    have hle : ∀ (x y : ∀ i, X i) i, dist (x i) (y i) ≤ DInf x y := fun x y i =>
      Finset.le_sup' (fun i => dist (x i) (y i)) (Finset.mem_univ i)
    have h0 : ∀ x y, 0 ≤ DInf x y := fun x y => dist_nonneg.trans (hle x y ⟨0, hr⟩)
    exact ⟨h0, fun x y => ⟨fun h => funext fun i => dist_le_zero.1 (h ▸ hle x y i), fun h => by
        subst h
        exact le_antisymm (Finset.sup'_le _ _ fun i _ => by simp) (h0 _ _)⟩,
      fun x y => by simp only [DInf, dist_comm],
      fun x y z => Finset.sup'_le _ _ fun i _ =>
        (dist_triangle _ (y i) _).trans (add_le_add (hle _ _ i) (hle _ _ i))⟩
