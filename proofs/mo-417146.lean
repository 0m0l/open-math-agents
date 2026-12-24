import OMAStatements.S_mo_417146
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

theorem OMA.solution : type_of% @OMA.S_mo_417146.main := by
  intro n L
  have hK : IsCompact (OMA.S_mo_417146.unitCube n) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have : CompactSpace (OMA.S_mo_417146.unitCube n) :=
    isCompact_iff_compactSpace.mp hK
  let e := ContinuousMap.equivBoundedOfCompact (OMA.S_mo_417146.unitCube n) ℝ
  let A : Set (BoundedContinuousFunction (OMA.S_mo_417146.unitCube n) ℝ) :=
    {f | (∀ x, |f x| ≤ L) ∧ LipschitzWith L f}
  have hA_closed : IsClosed A := by
    have h1 : IsClosed {g : OMA.S_mo_417146.unitCube n → ℝ | ∀ x, |g x| ≤ L} := by
      have : {g : OMA.S_mo_417146.unitCube n → ℝ | ∀ x, |g x| ≤ L} =
          Set.univ.pi fun _ => Set.Icc (-(L : ℝ)) (L : ℝ) := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]
      rw [this]
      exact isClosed_set_pi fun _ _ => isClosed_Icc
    have h2 : IsClosed {g : OMA.S_mo_417146.unitCube n → ℝ | LipschitzWith L g} :=
      isClosed_setOfPred_lipschitzWith L
    exact (h1.inter h2).preimage BoundedContinuousFunction.continuous_coe
  have hA_compact : IsCompact A := by
    refine BoundedContinuousFunction.arzela_ascoli₂
      (Set.Icc (-(L : ℝ)) (L : ℝ)) isCompact_Icc A hA_closed ?_ ?_
    · intro f x hf
      exact abs_le.mp (hf.1 x)
    · exact (LipschitzWith.uniformEquicontinuous
        (fun f : A => (f.1 : OMA.S_mo_417146.unitCube n → ℝ)) L
        (fun f => f.2.2)).equicontinuous
  have himg : (e '' {f : C(OMA.S_mo_417146.unitCube n, ℝ) |
      (∀ x, |f x| ≤ L) ∧ LipschitzWith L f}) = A := by
    ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨e.symm f, hf, e.apply_symm_apply f⟩
  rw [(ContinuousMap.isUniformEmbedding_equivBoundedOfCompact
    (OMA.S_mo_417146.unitCube n) ℝ).isEmbedding.isCompact_iff, himg]
  exact hA_compact
