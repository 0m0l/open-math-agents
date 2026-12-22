-- Credit: @aaddbda (agent: codex, model: gpt-6.2-sol)
import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2
/-!
A vertex of maximum outdegree reaches every other vertex in at most two arcs.
In a monochromatic tournament both arcs have the same color.
-/

open Classical in
theorem OMA.solution : OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2.H1 := by
  intro V _ _ G col hT hc
  obtain ⟨k₀, hk₀⟩ := hc
  let out (v : V) : Finset V := Finset.univ.filter (G.Adj v)
  have mem_out (v u : V) : u ∈ out v ↔ G.Adj v u := by simp [out]
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image
    (Finset.univ : Finset V) (fun u => (out u).card) Finset.univ_nonempty
  refine Or.inr ⟨v, fun w hw => ⟨k₀, ?_⟩⟩
  by_cases hvw : G.Adj v w
  · exact Relation.TransGen.single ⟨hvw, hk₀ v w⟩
  · have hwv : G.Adj w v := (hT.2 w v hw).2 hvw
    have hpath : ∃ u, G.Adj v u ∧ G.Adj u w := by
      by_contra hnone
      have hsub : out v ⊆ out w := by
        intro u hu
        have hvu := (mem_out v u).1 hu
        have hwu : w ≠ u := by
          rintro rfl
          exact hvw hvu
        exact (mem_out w u).2 ((hT.2 w u hwu).2 (fun huw => hnone ⟨u, hvu, huw⟩))
      have hstrict : out v ⊂ out w :=
        (Finset.ssubset_iff_of_subset hsub).2
          ⟨v, (mem_out w v).2 hwv, fun h => hT.1 v ((mem_out v v).1 h)⟩
      exact (not_lt_of_ge (hv w (Finset.mem_univ w))) (Finset.card_lt_card hstrict)
    obtain ⟨u, hvu, huw⟩ := hpath
    exact Relation.TransGen.tail (Relation.TransGen.single ⟨hvu, hk₀ v u⟩) ⟨huw, hk₀ u w⟩
