import OMAStatements.S_mo_107876
import Mathlib

/-!
Disproof. Let G be the circle group AddCircle 1 (written multiplicatively) with the discrete
topology, acting by rotations on the circle X = AddCircle 1. G is a discrete, hence locally
compact, topological group, the action is continuous, faithful and isometric (so distal), but G
is uncountable, so a discrete G cannot be sigma-compact.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107876.main) := by
  intro h
  have hf : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have key : ∀ (t : TopologicalSpace (Multiplicative (AddCircle (1 : ℝ)))),
      DiscreteTopology (Multiplicative (AddCircle (1 : ℝ))) → False := by
    intro t hd
    have hcont : ContinuousSMul (Multiplicative (AddCircle (1 : ℝ))) (AddCircle (1 : ℝ)) := by
      refine ⟨continuous_prod_of_discrete_left.2 fun g => ?_⟩
      change Continuous fun x : AddCircle (1 : ℝ) => Multiplicative.toAdd g + x
      exact continuous_const.add continuous_id
    have hfaith : FaithfulSMul (Multiplicative (AddCircle (1 : ℝ))) (AddCircle (1 : ℝ)) := by
      refine ⟨fun {g₁ g₂} hg => ?_⟩
      have h0 := hg 0
      change Multiplicative.toAdd g₁ + 0 = Multiplicative.toAdd g₂ + 0 at h0
      rw [add_zero, add_zero] at h0
      exact Multiplicative.toAdd.injective h0
    have hσ := h (Multiplicative (AddCircle (1 : ℝ))) (AddCircle (1 : ℝ)) inferInstance t
      inferInstance inferInstance inferInstance inferInstance ⟨0⟩ inferInstance hcont hfaith
      (fun x y hxy => ⟨dist x y, dist_pos.2 hxy, fun g => by
        change dist x y ≤ dist (Multiplicative.toAdd g + x) (Multiplicative.toAdd g + y)
        exact (dist_add_left _ _ _).ge⟩)
    obtain ⟨s, hs, hU⟩ := countable_cover_nhds_of_sigmaCompact
      (f := fun g : Multiplicative (AddCircle (1 : ℝ)) => ({g} : Set _))
      (fun g => mem_nhds_discrete.2 (Set.mem_singleton g))
    rw [Set.biUnion_of_singleton] at hU
    rw [hU] at hs
    have h1 : Countable (Multiplicative (AddCircle (1 : ℝ))) := Set.countable_univ_iff.1 hs
    have h2 : Countable (AddCircle (1 : ℝ)) := Multiplicative.ofAdd.injective.countable
    have h3 : Countable (Set.Ico (0 : ℝ) (0 + 1)) :=
      (AddCircle.equivIco (1 : ℝ) 0).symm.injective.countable
    have h4 := Cardinal.mk_le_aleph0_iff.2 h3
    rw [Cardinal.mk_Ico_real (by norm_num)] at h4
    exact absurd h4 (not_le.2 Cardinal.aleph0_lt_continuum)
  exact key ⊥ (@DiscreteTopology.mk _ ⊥ rfl)
