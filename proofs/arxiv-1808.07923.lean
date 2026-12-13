import OMAStatements.S_arxiv_1808_07923

/-!
# Proof of arxiv-1808.07923

Proves Lemma 2.6 of Guilbault--Moran--Tirel: in a compact metric space `Y`, the open-cover
nullity condition along cofinite `g : G` is equivalent to eventual small diameter of
`translated e C g`:
- Forward (`→`): cover `Y` by balls of radius `ε / 3`; any set contained in one such ball has
  diameter at most `2 * (ε / 3) < ε`.
- Backward (`←`): use the Lebesgue number lemma on compact `Y` to obtain `δ > 0` such that
  every `δ`-ball lies inside a member of `U`; when `diam (translated e C g) < δ`, either
  `translated e C g = ∅` (subset of any member of `U`, which is nonempty since `Y` is nonempty)
  or picking a point `y ∈ translated e C g` puts the whole translate inside `Metric.ball y δ ⊆ V`.
-/

namespace OMA.P_arxiv_1808_07923

open Filter Set Topology

end OMA.P_arxiv_1808_07923

open OMA.S_arxiv_1808_07923 Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_07923.main := by
  intro G X Y _ _ _ _ _ _ _ Z e _ _ _ _ _
  constructor
  · intro hcov C hC ε hε
    let U : Set (Set Y) := Set.range (fun y : Y => Metric.ball y (ε / 3))
    have hUopen : ∀ V ∈ U, IsOpen V := by
      rintro V ⟨y, rfl⟩
      exact Metric.isOpen_ball
    have hUcov : ⋃₀ U = univ := by
      ext y
      refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
      exact mem_sUnion.mpr ⟨Metric.ball y (ε / 3), ⟨y, rfl⟩, Metric.mem_ball_self (by positivity)⟩
    filter_upwards [hcov C hC U hUopen hUcov] with g hg
    rcases hg with ⟨V, ⟨y, rfl⟩, hsub⟩
    have hdiam_le : Metric.diam (translated e C g) ≤ 2 * (ε / 3) :=
      (Metric.diam_mono hsub Metric.isBounded_ball).trans (Metric.diam_ball (by positivity))
    linarith
  · intro hdiam C hC U hUopen hUcov
    have hcover : ∀ y : Y, ∃ V ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball y (2 * r) ⊆ V := by
      intro y
      have hy : y ∈ ⋃₀ U := hUcov.symm ▸ mem_univ y
      obtain ⟨V, hVU, hyV⟩ := mem_sUnion.mp hy
      obtain ⟨r2, hr2_pos, hr2_sub⟩ := Metric.isOpen_iff.mp (hUopen V hVU) y hyV
      refine ⟨V, hVU, r2 / 2, half_pos hr2_pos, ?_⟩
      simpa [two_mul] using hr2_sub
    choose V_of hV_mem r_of hr_pos hr_sub using hcover
    have hball_cov : univ ⊆ ⋃ y : Y, Metric.ball y (r_of y) := fun y _ =>
      mem_iUnion.mpr ⟨y, Metric.mem_ball_self (hr_pos y)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y : Y => Metric.ball y (r_of y))
      (fun _ => Metric.isOpen_ball) hball_cov
    obtain ⟨y0⟩ := ‹Nonempty Y›
    have ht_ne : t.Nonempty := by
      have hy0 := ht (mem_univ y0)
      simp only [mem_iUnion, exists_prop] at hy0
      obtain ⟨y, hyt, _⟩ := hy0
      exact ⟨y, hyt⟩
    let δ : ℝ := t.inf' ht_ne r_of
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun y _ => hr_pos y
    filter_upwards [hdiam C hC δ hδ_pos] with g hg
    by_cases hne : (translated e C g).Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hy_cov := ht (mem_univ y)
      simp only [mem_iUnion, exists_prop] at hy_cov
      obtain ⟨y', hy't, hy'_ball⟩ := hy_cov
      refine ⟨V_of y', hV_mem y', fun z hz => hr_sub y' ?_⟩
      have hbd : Bornology.IsBounded (translated e C g) :=
        isCompact_univ.isBounded.subset (subset_univ _)
      have hzy : dist z y < δ := (Metric.dist_le_diam_of_mem hbd hz hy).trans_lt hg
      have hyy' : dist y y' < r_of y' := Metric.mem_ball.mp hy'_ball
      have hδ_le : δ ≤ r_of y' := Finset.inf'_le r_of hy't
      exact Metric.mem_ball.mpr (by linarith [dist_triangle z y y'])
    · rw [not_nonempty_iff_eq_empty] at hne
      obtain ⟨y⟩ := ‹Nonempty Y›
      have hy : y ∈ ⋃₀ U := hUcov.symm ▸ mem_univ y
      obtain ⟨V, hVU, _⟩ := mem_sUnion.mp hy
      exact ⟨V, hVU, by rw [hne]; exact empty_subset V⟩
