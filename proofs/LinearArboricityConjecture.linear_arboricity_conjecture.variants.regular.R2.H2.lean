import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2

/-
# Restriction of Linear Forest Decompositions to Induced Subgraphs (`R2.H2`)

Given an induced subgraph embedding `f : V → W` of `G` into `G'` and a decomposition of `G'` into
`m` linear forests `D i`, pulling back each `D i` along `f` yields a decomposition of `G` into
`m` linear forests.
-/

namespace OMA.LinearArboricityRegularR2H2

open SimpleGraph LinearArboricityConjecture

private lemma isAcyclic_comap {V W : Type} {F : SimpleGraph W} {f : V → W}
    (hf : Function.Injective f) (hF : F.IsAcyclic) : (F.comap f).IsAcyclic := by
  intro v c hc
  let hom : (F.comap f) →g F := ⟨f, fun hadj => hadj⟩
  have hmap : (c.map hom).IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · have hnodup : c.edges.Nodup := hc.edges_nodup
      rw [SimpleGraph.Walk.edges_map]
      exact hnodup.map (Sym2.map.injective hf)
    · intro hnil
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp at hnil
    · have hsupp : c.support.tail.Nodup := hc.support_nodup
      rw [SimpleGraph.Walk.support_map, ← List.map_tail]
      exact hsupp.map hf
  exact hF (c.map hom) hmap

private lemma ncard_neighborSet_comap_le {V W : Type} [Finite W] {F : SimpleGraph W} {f : V → W}
    (hf : Function.Injective f) (v : V) :
    ((F.comap f).neighborSet v).ncard ≤ (F.neighborSet (f v)).ncard := by
  have hsub : f '' (F.comap f).neighborSet v ⊆ F.neighborSet (f v) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hu
  rw [← Set.ncard_image_of_injective _ hf]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

end OMA.LinearArboricityRegularR2H2

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2.H2 := by
  intro V W _ G G' f m hf hind hdec
  obtain ⟨D, hDf, hD⟩ := hdec
  refine ⟨fun i => (D i).comap f, ?_, ?_⟩
  · intro i
    refine ⟨⟨OMA.LinearArboricityRegularR2H2.isAcyclic_comap hf (hDf i).1.1, fun v => ?_⟩, ?_⟩
    · exact (OMA.LinearArboricityRegularR2H2.ncard_neighborSet_comap_le hf v).trans ((hDf i).1.2 (f v))
    · intro u v huv
      exact (hind u v).mpr ((hDf i).2 huv)
  · intro u v
    rw [hind u v]
    exact hD (f u) (f v)
