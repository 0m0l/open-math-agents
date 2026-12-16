import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2_H2_R1_H1_R1

/-! A separating projection orders at least half of the segments after a choice of sign. -/

-- Credit: @longvvy

open EuclideanGeometry
open scoped Classical Finset

-- Finite forbidden slopes, as in the sibling reduction R12.H2.R1.H3.R2.H1.R1.
private lemma separating_projection (S : Finset ℝ²) :
    ∃ f : ℝ² →ₗ[ℝ] ℝ, Set.InjOn f (S : Set ℝ²) := by
  let bad := (S ×ˢ S).image (fun p => (p.2 0 - p.1 0) / (p.1 1 - p.2 1))
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset bad
  refine ⟨PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0 + k • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1, ?_⟩
  intro p hp q hq he
  change p 0 + k * p 1 = q 0 + k * q 1 at he
  by_cases h : p 1 = q 1
  · rw [h] at he
    ext i
    fin_cases i
    · exact add_right_cancel he
    · exact h
  · exfalso
    apply hk
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1_H1_R1.H2 := by
  intro A B Q geom
  obtain ⟨f, inj⟩ := separating_projection (A ∪ B)
  let forward := fun q : ℝ² × ℝ² × ℝ² × ℝ² => f q.1 < f q.2.2.2
  have total : ((Q.filter forward).card : ℝ) +
      (Q.filter (fun q => ¬ forward q)).card = Q.card := by
    exact_mod_cast Q.card_filter_add_card_filter_not forward
  suffices ∃ (g : ℝ² →ₗ[ℝ] ℝ) (T : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      Set.InjOn g ((A ∪ B : Finset ℝ²) : Set ℝ²) ∧ T ⊆ Q ∧
      (Q.card : ℝ) / 2 ≤ T.card ∧ ∀ q ∈ T, g q.1 < g q.2.2.2 by
    obtain ⟨g, T, hgi, sub, size, ord⟩ := this
    refine ⟨g, T, hgi, sub, size, ?_⟩
    intro q hq
    obtain ⟨_, _, _, _, _, s, t, hs, hst, ht, hu, hv⟩ := geom q (sub hq)
    have pos := sub_pos.mpr (ord q hq)
    rw [hu, hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · linarith only [mul_pos hs pos]
    · linarith only [mul_pos (sub_pos.mpr hst) pos]
    · linarith only [mul_pos (sub_pos.mpr ht) pos]
  by_cases half : (Q.card : ℝ) / 2 ≤ (Q.filter forward).card
  · exact ⟨f, _, inj, Finset.filter_subset forward Q, half,
      fun _ h => (Finset.mem_filter.mp h).2⟩
  · refine ⟨-f, Q.filter (fun q => ¬ forward q), ?_, Finset.filter_subset _ _, by linarith, ?_⟩
    · intro p hp q hq he
      exact inj hp hq (neg_injective he)
    · intro q hq
      obtain ⟨mem, rev⟩ := Finset.mem_filter.mp hq
      obtain ⟨ha, hb, _, _, ne, _⟩ := geom q mem
      have diff : f q.1 ≠ f q.2.2.2 :=
        fun e => ne (inj (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb) e)
      exact neg_lt_neg (lt_of_le_of_ne (le_of_not_gt rev) diff.symm)
