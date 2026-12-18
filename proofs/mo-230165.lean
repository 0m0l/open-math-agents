import OMAStatements.S_mo_230165
import Mathlib

-- Problem: mo-230165
-- Upstream: https://mathoverflow.net/questions/230165
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped ContDiff Manifold Topology


theorem OMA.solution : type_of% @OMA.S_mo_230165.main := by
  intro E _ _ M _ _ _ A ℱ f
  constructor
  · rintro ⟨F, ⟨hs, hf⟩, _⟩ i
    exact ⟨F, hs.contMDiffOn, fun a x _ => hf a x⟩
  intro h
  choose a ha using fun p => (ℱ.isPartition p).exists
  let F : M → ℝ := fun p => f (a p) ⟨p, ha p⟩
  have hf : ∀ b (x : ℱ.leaf b), F x = f b x := by
    rintro b ⟨p, hp⟩
    have e : b = a p := (ℱ.isPartition p).unique hp (ha p)
    subst b
    rfl
  refine ⟨F, ⟨?_, hf⟩, ?_⟩
  · intro p
    have hp : p ∈ ⋃ i, ℱ.U i := by rw [ℱ.cover_U]; exact Set.mem_univ p
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨G, hs, hg⟩ := h i
    have hn := (ℱ.isOpen_U i).mem_nhds hi
    apply (hs.contMDiffAt hn).congr_of_eventuallyEq
    exact Filter.eventually_of_mem hn fun q hq => (hg (a q) ⟨q, ha q⟩ hq).symm
  · intro G hG
    funext p
    exact hG.2 (a p) ⟨p, ha p⟩
