import OMAStatements.S_mo_316981
import Mathlib

-- Problem: mo-316981
-- Upstream: https://mathoverflow.net/questions/316981
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_316981.main := by
  intro S S' X X' f g _ U i _ hU hsub Y j
  have hop : IsOpenMap (pullback.snd f g) := (pullback.snd f g).isOpenMap
  have hd : Dense ((pullback.snd f g) ⁻¹' U) := hU.preimage hop
  have hcl : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  have huniv : Set.range i = Set.univ := by
    have := hd.mono hsub
    rw [← hcl.closure_eq]; exact this.closure_eq
  have : Surjective i := ⟨Set.range_eq_univ.mp huniv⟩
  have hh : IsHomeomorph (pullback.fst j i) := by
    rw [isHomeomorph_iff_isEmbedding_surjective]
    exact ⟨(pullback.fst j i).isClosedEmbedding.isEmbedding, (pullback.fst j i).surjective⟩
  refine ⟨hh, ?_⟩
  let e := hh.homeomorph _
  constructor
  · intro _
    refine ⟨?_⟩
    have := (isPreconnected_univ (α := ↥(pullback j i))).image e e.continuous.continuousOn
    rwa [Set.image_univ_of_surjective e.surjective] at this
  · intro _
    refine ⟨?_⟩
    have := (isPreconnected_univ (α := ↥Y)).image e.symm e.symm.continuous.continuousOn
    rwa [Set.image_univ_of_surjective e.symm.surjective] at this
