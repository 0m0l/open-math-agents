import OMAStatements.S_arxiv_2011_09615

open OMA.S_arxiv_2011_09615

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09615.main := by
  intro X inst hu K hK r hr h0 hb ρ hρ
  have h2 : 0 < 2 * ρ := by linarith
  have hd : dist (r ρ) (r (2 * ρ)) = ρ := by
    rw [hr _ _ hρ.le h2.le, abs_of_nonpos (by linarith)]
    ring
  have hz : dist (r 0) (r ρ) = ρ := by
    rw [hr _ _ (by norm_num) hρ.le, abs_of_nonpos (by linarith)]
    ring
  have hz2 : dist (r 0) (r (2 * ρ)) = 2 * ρ := by
    rw [hr _ _ (by norm_num) h2.le, abs_of_nonpos (by linarith)]
    ring
  have lower (x : X) (hx : x ∈ K) (t : ℝ) (ht : 0 < t) :
      t ≤ dist x (r t) := by
    by_contra! h
    have hm : x ∈ Metric.ball (r t) t ∩ K := ⟨Metric.mem_ball.mpr h, hx⟩
    rw [hb t ht] at hm
    exact hm
  ext x
  constructor
  · rintro ⟨hx, hxK⟩
    have hx1 : dist x (r ρ) = ρ :=
      le_antisymm (Metric.mem_closedBall.mp hx) (lower x hxK ρ hρ)
    have hx2 : dist x (r (2 * ρ)) = 2 * ρ := by
      apply le_antisymm _ (lower x hxK _ h2)
      calc
        dist x (r (2 * ρ)) ≤ dist x (r ρ) + dist (r ρ) (r (2 * ρ)) :=
          dist_triangle _ _ _
        _ = 2 * ρ := by rw [hx1, hd]; ring
    apply Set.mem_singleton_iff.mpr
    apply hu (r ρ) (r (2 * ρ)) x (r 0) (by rwa [hd])
    · rw [hx1, hd]
    · rw [hx2, hd]
    · rw [hz, hd]
    · rw [hz2, hd]
  · intro hx
    have he : x = r 0 := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨Metric.mem_closedBall.mpr hz.le, h0⟩
