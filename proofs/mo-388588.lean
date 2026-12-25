import OMAStatements.S_mo_388588

open OMA.S_mo_388588

namespace OMA.P_mo_388588

abbrev E := EuclideanSpace ℝ (Fin 3)

def fold (x : E) : E :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then |x i| else x i)

theorem continuous_fold : Continuous fold := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs <;> fun_prop

theorem norm_fold (x : E) : ‖fold x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, fold, Fin.sum_univ_three]

theorem fold_fixed (x : E) (hx : 0 ≤ x 0) : fold x = x := by
  ext i
  fin_cases i <;> simp [fold, abs_of_nonneg hx]

end OMA.P_mo_388588

open OMA.P_mo_388588

theorem OMA.solution : type_of% @OMA.S_mo_388588.main := by
  let B : Set E := Metric.closedBall 0 1
  let H : Set E := {x | ‖x‖ ≤ 1 ∧ 0 ≤ x 0}
  have hH : IsClosed H :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0))
  have hHB : H ⊆ B := fun x hx ↦ by
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hx.1
  letI : CompactSpace H :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : E) 1).of_isClosed_subset hH hHB)
  letI : Nonempty H := ⟨⟨0, by simp [H]⟩⟩
  obtain ⟨c, hc, hcs⟩ := exists_nat_bool_continuous_surjective_of_compact H
  let f : C(cantorSet, E) :=
    ⟨fun x ↦ (c (cantorSetHomeomorphNatToBool x) : E),
      continuous_subtype_val.comp (hc.comp cantorSetHomeomorphNatToBool.continuous)⟩
  have hf (x : cantorSet) : f x ∈ B :=
    hHB (c (cantorSetHomeomorphNatToBool x)).property
  letI : TietzeExtension B := Set.instTietzeExtensionUnitClosedBall (𝕜 := ℝ)
  obtain ⟨g, hgB, hg⟩ := f.exists_forall_mem_restrict_eq isClosed_cantorSet hf
  refine ⟨fun t ↦ fold (g (t : ℝ)),
    continuous_fold.comp (g.continuous.comp continuous_subtype_val), ?_⟩
  change Set.range (fun t : unitInterval ↦ fold (g (t : ℝ))) = H
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    change ‖fold (g (t : ℝ))‖ ≤ 1 ∧ 0 ≤ fold (g (t : ℝ)) 0
    refine ⟨?_, ?_⟩
    · rw [norm_fold]
      simpa [B, Metric.mem_closedBall, dist_zero_right] using hgB (t : ℝ)
    · simpa [fold, PiLp.toLp_apply] using abs_nonneg (g (t : ℝ) 0)
  · intro x hx
    obtain ⟨a, ha⟩ := hcs ⟨x, hx⟩
    let z := cantorSetHomeomorphNatToBool.symm a
    refine ⟨⟨(z : ℝ), cantorSet_subset_unitInterval z.property⟩, ?_⟩
    have hz : g (z : ℝ) = f z :=
      congrArg (fun k : C(cantorSet, E) ↦ k z) hg
    have hfx : f z = x := by
      change (c (cantorSetHomeomorphNatToBool (cantorSetHomeomorphNatToBool.symm a)) : E) = x
      rw [Homeomorph.apply_symm_apply, ha]
    change fold (g (z : ℝ)) = x
    rw [hz, hfx, fold_fixed x hx.2]
