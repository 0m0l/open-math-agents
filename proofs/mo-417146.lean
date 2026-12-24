import OMAStatements.S_mo_417146
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UniformSpace.Ascoli

open OMA.S_mo_417146

theorem OMA.solution : type_of% @OMA.S_mo_417146.main := by
  intro n L
  let X := unitCube n
  let S : Set C(X, ℝ) := {f | (∀ x : X, |f x| ≤ L) ∧ LipschitzWith L f}
  let B : Set (X → ℝ) := Set.pi Set.univ fun _ : X => Set.Icc (-(L : ℝ)) (L : ℝ)
  let D : Set (X → ℝ) := {f | LipschitzWith L f}
  change IsCompact S
  apply ArzelaAscoli.isCompact_of_equicontinuous S
  · have hImage : ContinuousMap.toFun '' S = B ∩ D := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨fun x _ => abs_le.mp (hg.1 x), hg.2⟩
      · intro hf
        have hLip : LipschitzWith L f := hf.2
        exact ⟨⟨f, hLip.continuous⟩,
          ⟨fun x => abs_le.mpr (hf.1 x (Set.mem_univ x)), hLip⟩, rfl⟩
    rw [hImage]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_setOfPred_lipschitzWith L)
  · apply Metric.equicontinuous_of_continuity_modulus (fun r => (L : ℝ) * r)
    · have h : Continuous (fun r : ℝ => (L : ℝ) * r) :=
        continuous_const.mul continuous_id
      have ht := h.continuousAt (x := (0 : ℝ))
      unfold ContinuousAt at ht
      simpa only [mul_zero] using ht
    · intro x y f
      exact f.property.2.dist_le_mul x y
