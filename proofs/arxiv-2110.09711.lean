import OMAStatements.S_arxiv_2110_09711

-- Per coordinate: g(z)_j fixed forces z_j = g(z)_j, and z_j free forces g(z)_j free (nlinarith).
-- Then split on whether every fixed coordinate of z stays fixed; otherwise the free set grows strictly.
open Finset OMA.S_arxiv_2110_09711 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_09711.main := by
  intro d a t z ha hg hz
  have hz := isClosed_Icc.frontier_subset hz
  have hw := hg hz
  have L j : ((a j * z j + t j = 0 ∨ a j * z j + t j = 1) → z j = a j * z j + t j) ∧
      (0 < z j ∧ z j < 1 → 0 < a j * z j + t j ∧ a j * z j + t j < 1) := by
    have h0 := (hg ⟨le_rfl, zero_le_one⟩).1 j
    have h1 := (hg ⟨zero_le_one, le_rfl⟩).2 j
    have h2 : 0 ≤ z j := hz.1 j
    have h3 : z j ≤ 1 := hz.2 j
    have h4 : 0 < a j := (ha j).1
    simp [diagMap] at h0 h1
    exact ⟨by rintro (h|h) <;> nlinarith, fun ⟨h, h'⟩ => ⟨by nlinarith, by nlinarith⟩⟩
  refine ⟨Set.image_subset_iff.2 fun x ⟨hx, e⟩ =>
    ⟨hg hx, fun j h => congrArg (a j * · + t j) (e j ((L j).1 h ▸ h))⟩, ?_⟩
  by_cases H : ∀ j, (z j = 0 ∨ z j = 1) → (a j * z j + t j = 0 ∨ a j * z j + t j = 1)
  · exact .inl (Set.ext fun x => and_congr_right fun _ => forall_congr' fun j =>
      imp_congr_ctx ⟨fun h => (L j).1 h ▸ h, H j⟩ fun h => (L j).1 (H j h) ▸ .rfl)
  · push Not at H
    let ⟨j, hj, h0, h1⟩ := H
    exact .inr (card_lt_card ((ssubset_iff_of_subset (monotone_filter_right _ fun i _ => (L i).2)).2
      ⟨j, (mem_filter_univ _).2 ⟨(hw.1 j).lt_of_ne h0.symm, (hw.2 j).lt_of_ne h1⟩,
        by rcases hj with e | e <;> simp [e]⟩))
