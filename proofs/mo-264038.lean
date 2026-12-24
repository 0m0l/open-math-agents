import OMAStatements.S_mo_264038
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264038.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr d hd hne dInf d2 d1
    have hle : ∀ i, d i ≤ dInf := fun i => Finset.le_sup' d (Finset.mem_univ i)
    have h0 : 0 ≤ dInf := (hd ⟨0, hr⟩).trans (hle _)
    have hs : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : 0 ≤ d1 := Finset.sum_nonneg fun i _ => hd i
    have a : dInf ≤ d2 := by
      apply Finset.sup'_le
      intro i _
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (f := fun i => d i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    have b : d2 ≤ d1 := by
      refine Real.sqrt_le_iff.2 ⟨h1, ?_⟩
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hd i
    have c : d1 ≤ Real.sqrt r * d2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      show d1 ≤ Real.sqrt r * Real.sqrt _
      rw [← Real.sqrt_mul (Nat.cast_nonneg r)]
      exact Real.le_sqrt_of_sq_le this
    have e : d2 ≤ Real.sqrt r * dInf := by
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) h0, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
      have := Finset.sum_le_card_nsmul Finset.univ (fun i => d i ^ 2) (dInf ^ 2)
        (fun i _ => pow_le_pow_left₀ (hd i) (hle i) 2)
      simpa using this
    have f : d1 ≤ (r:ℝ) * dInf := by
      have := Finset.sum_le_card_nsmul Finset.univ d dInf (fun i _ => hle i)
      simpa using this
    exact ⟨a, b, c, e, f⟩
  · intro r X _ D1
    refine ⟨fun x y => Finset.sum_nonneg fun i _ => dist_nonneg, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
    · show (∑ i, dist (x i) (y i)) = 0 ↔ x = y
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => dist_nonneg]
      simp [funext_iff]
    · simp only [D1, dist_comm]
    · show _ ≤ (∑ i, dist (x i) (y i)) + ∑ i, dist (y i) (z i)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => dist_triangle _ _ _
  · intro r hr X _ hne DInf
    have hle : ∀ (x y : ∀ i, X i) i, dist (x i) (y i) ≤ DInf x y := fun x y i =>
      Finset.le_sup' (fun i => dist (x i) (y i)) (Finset.mem_univ i)
    have h0 : ∀ x y, 0 ≤ DInf x y := fun x y => dist_nonneg.trans (hle x y ⟨0, hr⟩)
    refine ⟨h0, fun x y => ⟨fun h => ?_, fun h => ?_⟩, fun x y => ?_, fun x y z => ?_⟩
    · funext i
      exact dist_le_zero.1 (h ▸ hle x y i)
    · subst h
      exact le_antisymm (Finset.sup'_le _ _ fun i _ => by simp) (h0 _ _)
    · simp only [DInf, dist_comm]
    · exact Finset.sup'_le _ _ fun i _ => (dist_triangle _ (y i) _).trans (add_le_add (hle _ _ i) (hle _ _ i))
  · constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
