import OMAStatements.S_mo_207157

open Set Finset OMA.S_mo_207157

theorem OMA.solution : type_of% @OMA.S_mo_207157.main := by
  constructor
  · intro n s hs x
    have hm : vertexMixtures s = convexHull ℝ (s : Set (E n)) := by
      ext y
      exact (Finset.mem_convexHull' (R := ℝ)).symm
    unfold fromVertices
    rw [hm, add_le_iff_nonpos_right]
    have hne : (convexHull ℝ (s : Set (E n))).Nonempty := by
      obtain ⟨y,hy⟩ := hs
      exact ⟨y, subset_convexHull ℝ _ hy⟩
    have hc := (s.finite_toSet.isCompact_convexHull ℝ).isClosed
    have he : Metric.infDist x (convexHull ℝ (s : Set (E n))) ≤ 0 ↔
        Metric.infDist x (convexHull ℝ (s : Set (E n))) = 0 :=
      ⟨fun h => le_antisymm h Metric.infDist_nonneg, Eq.le⟩
    exact he.trans ((hc.mem_iff_infDist_zero hne).symm)
  · intro n m a b x
    unfold fromHalfspaces
    rw [add_le_iff_nonpos_right]
    constructor
    · intro h i
      have hnonneg (j : Fin m) : 0 ≤ max 0 (a j x - b j) := le_max_left _ _
      have hi := single_le_sum (fun j _ => hnonneg j) (mem_univ i)
      have ht := hi.trans h
      linarith [le_max_right 0 (a i x - b i)]
    · intro h
      simp [max_eq_left (sub_nonpos.mpr (h _))]
