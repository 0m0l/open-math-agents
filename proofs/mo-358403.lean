import OMAStatements.S_mo_358403
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_358403.main := by
  intro E F G _ _ _ _ i hi hinj f hf hK
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K, hKc, hev⟩ := hK x
  refine hKc.tendsto_nhds_of_unique_mapClusterPt hev (fun z _ hz => ?_)
  have h1 : MapClusterPt (i z) (𝓝 x) (i ∘ f) :=
    MapClusterPt.continuousAt_comp hi.continuousAt hz
  have h2 : Tendsto (i ∘ f) (𝓝 x) (𝓝 (i (f x))) := hf.continuousAt
  apply hinj
  exact eq_of_nhds_neBot (h1.clusterPt.mono h2)
