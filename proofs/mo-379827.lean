import OMAStatements.S_mo_379827
import Mathlib

open Metric in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_379827.main := by
  intro n A coord _ hdiff hdec D K hK
  have hform : ∀ (f : A) (x : OMA.S_mo_379827.V n), (D f).val x =
      ∑ i, OMA.S_mo_379827.slope f x i * (D (coord i)).val x := by
    intro f x
    obtain ⟨k, u, v, huv, hr⟩ := hdec f x
    have hf : f = OMA.S_mo_379827.remainder coord f x + algebraMap ℂ A (f.val x) +
        ∑ i, OMA.S_mo_379827.slope f x i • (coord i - algebraMap ℂ A (x i)) := by
      unfold OMA.S_mo_379827.remainder
      abel
    have hDr : (D (OMA.S_mo_379827.remainder coord f x)).val x = 0 := by
      rw [hr, map_sum]
      simp [Derivation.leibniz, huv]
    conv_lhs => rw [hf]
    simp only [map_add, map_sum, map_sub, Derivation.map_algebraMap, sub_zero]
    simp [hDr]
    first
      | rfl
      | (apply Finset.sum_congr rfl; intro i _
         have e : D (coord i - algebraMap ℂ A (x i)) = D (coord i) - D (algebraMap ℂ A (x i)) :=
           by first
                | exact map_sub D _ _
                | exact D.map_sub _ _
                | exact D.toLinearMap.map_sub _ _
         rw [e, Derivation.map_algebraMap]; simp)
  have hLc : IsCompact (K + closedBall (0 : OMA.S_mo_379827.V n) 1) :=
    hK.add (isCompact_closedBall _ _)
  refine ⟨K + closedBall 0 1, hLc, ?_⟩
  have hb : ∀ i, ∃ Ci, ∀ x ∈ K, ‖(D (coord i)).val x‖ ≤ Ci := fun i =>
    hK.exists_bound_of_continuousOn (D (coord i)).val.continuous.continuousOn
  choose Ci hCi using hb
  refine ⟨∑ i, max (Ci i) 0, Finset.sum_nonneg (fun i _ => le_max_right _ _), ?_⟩
  intro f M hM hfM x hx
  rw [hform]
  have hslope : ∀ i, ‖OMA.S_mo_379827.slope f x i‖ ≤ M := by
    intro i
    have hg : Differentiable ℂ (fun z : ℂ => f.val (x + z • Pi.single i (1 : ℂ))) :=
      (hdiff f).comp ((differentiable_const _).add (differentiable_id.smul_const _))
    have hmem : ∀ z ∈ sphere (0 : ℂ) 1, x + z • Pi.single i (1 : ℂ) ∈ K + closedBall 0 1 := by
      intro z hz
      refine Set.add_mem_add hx ?_
      rw [mem_closedBall, dist_zero_right]
      rw [mem_sphere, dist_zero_right] at hz
      refine (norm_smul_le _ _).trans ?_
      rw [hz, one_mul]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j => ?_)
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_apply, h]
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1) one_pos
      hg.diffContOnCl (fun z hz => hfM _ (hmem z hz))
    simpa [OMA.S_mo_379827.slope] using this
  calc ‖∑ i, OMA.S_mo_379827.slope f x i * (D (coord i)).val x‖
      ≤ ∑ i, ‖OMA.S_mo_379827.slope f x i * (D (coord i)).val x‖ := norm_sum_le _ _
    _ ≤ ∑ i, M * max (Ci i) 0 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hslope i) ((hCi i x hx).trans (le_max_left _ _)) (norm_nonneg _) hM
    _ = (∑ i, max (Ci i) 0) * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
