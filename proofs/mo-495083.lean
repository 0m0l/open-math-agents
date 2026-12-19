import OMAStatements.S_mo_495083
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps

theorem OMA.solution : type_of% @OMA.S_mo_495083.main := by
  intro V W _ _ _ _ G H _ _ φ
  have hdeg : ∀ v : V, H.degree (φ v) = G.degree v := by
    intro v
    have hmap : (G.neighborFinset v).map φ.toEquiv.toEmbedding = H.neighborFinset (φ v) := by
      ext w
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact φ.map_rel_iff.mpr hu
      · intro hw
        refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
        have h1 : H.Adj (φ v) (φ (φ.symm w)) := by simpa using hw
        exact φ.map_rel_iff.mp h1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← hmap, Finset.card_map]
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · intro d
    constructor
    · intro hG w
      have h1 := hdeg (φ.symm w)
      rw [φ.apply_symm_apply] at h1
      rw [h1]
      exact hG (φ.symm w)
    · intro hH v
      rw [← hdeg v]
      exact hH (φ v)
  · have hsumG := G.sum_degrees_eq_twice_card_edges
    have hsumH := H.sum_degrees_eq_twice_card_edges
    have hsumEq : ∑ w : W, H.degree w = ∑ v : V, G.degree v := by
      rw [← Equiv.sum_comp φ.toEquiv (fun w => H.degree w)]
      exact Finset.sum_congr rfl fun v _ => hdeg v
    omega
  · have huniv : (Finset.univ : Finset W).val = (Finset.univ : Finset V).val.map φ := by
      have hfin : (Finset.univ : Finset W) = (Finset.univ : Finset V).map φ.toEquiv.toEmbedding := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_map, Equiv.toEmbedding_apply, true_and, true_iff]
        exact ⟨φ.symm w, φ.apply_symm_apply w⟩
      rw [hfin]
      rfl
    rw [huniv, Multiset.map_map]
    congr 1
    funext v
    exact hdeg v
