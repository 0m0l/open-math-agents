import OMAStatements.S_mo_397788
import Mathlib

namespace OMA.P_mo_397788

open MeasureTheory Filter Topology

end OMA.P_mo_397788

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_397788.main := by
  intro Ω m0 μ _ ℱ X p hp1 hp_top hsub hmemLp
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  constructor
  · rintro ⟨Y, hY, htend⟩
    have hunif : UnifIntegrable X p μ :=
      unifIntegrable_of_tendsto_Lp hp1 hp_top hmemLp hY htend
    have hmeas : ∀ k, AEStronglyMeasurable (X k) μ := fun k => (hmemLp k).1
    rw [ENNReal.tendsto_atTop_zero] at htend
    obtain ⟨N, hN⟩ := htend 1 zero_lt_one
    let Ctail : NNReal := 1 + (eLpNorm Y p μ).toNNReal
    let C : NNReal := ((Finset.range N).sup (fun k => (eLpNorm (X k) p μ).toNNReal)) ⊔ Ctail
    refine ⟨hmeas, hunif, C, fun k => ?_⟩
    by_cases hk : k < N
    · have hle : (eLpNorm (X k) p μ).toNNReal ≤ C := by
        dsimp [C]
        exact le_trans
          (Finset.le_sup (f := fun k => (eLpNorm (X k) p μ).toNNReal) (Finset.mem_range.2 hk))
          le_sup_left
      calc eLpNorm (X k) p μ
          = ((eLpNorm (X k) p μ).toNNReal : ENNReal) :=
            (ENNReal.coe_toNNReal (hmemLp k).eLpNorm_ne_top).symm
        _ ≤ (C : ENNReal) := ENNReal.coe_le_coe.2 hle
    · have hkN : N ≤ k := Nat.le_of_not_lt hk
      have hsub_le : eLpNorm (X k - Y) p μ ≤ 1 := hN k hkN
      have hXeq : X k = (X k - Y) + Y := by
        ext ω
        simp
      have hadd : eLpNorm (X k) p μ ≤ eLpNorm (X k - Y) p μ + eLpNorm Y p μ := by
        nth_rw 1 [hXeq]
        exact eLpNorm_add_le ((hmemLp k).1.sub hY.1) hY.1 hp1
      have hYcoe : eLpNorm Y p μ = ((eLpNorm Y p μ).toNNReal : ENNReal) :=
        (ENNReal.coe_toNNReal hY.eLpNorm_ne_top).symm
      calc eLpNorm (X k) p μ
          ≤ eLpNorm (X k - Y) p μ + eLpNorm Y p μ := hadd
        _ ≤ 1 + ((eLpNorm Y p μ).toNNReal : ENNReal) := by
          rw [← hYcoe]
          exact add_le_add hsub_le le_rfl
        _ = (Ctail : ENNReal) := by simp [Ctail]
        _ ≤ (C : ENNReal) := ENNReal.coe_le_coe.2 le_sup_right
  · intro hUI
    obtain ⟨hmeas, hunif, R, hR⟩ := hUI
    have hY_memLp : MemLp (ℱ.limitProcess X μ) p μ :=
      MeasureTheory.Filtration.memLp_limitProcess_of_eLpNorm_bdd hmeas hR
    have hR1 : ∀ k, eLpNorm (X k) 1 μ ≤ R := fun k => by
      have h1p : eLpNorm (X k) 1 μ ≤ eLpNorm (X k) p μ := by
        simpa using eLpNorm_le_eLpNorm_of_exponent_le hp1 (hmeas k)
      exact h1p.trans (hR k)
    have hae : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) :=
      hsub.ae_tendsto_limitProcess hR1
    refine ⟨ℱ.limitProcess X μ, hY_memLp, ?_⟩
    exact tendsto_Lp_finite_of_tendsto_ae hp1 hp_top hmeas hY_memLp hunif hae
