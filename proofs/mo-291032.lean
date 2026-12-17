import OMAStatements.S_mo_291032

open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_291032.main := by
  intro X _ μ H _ _ _ _ _ _ F
  let S : Submodule ℂ (Lp H 2 μ) :=
    { carrier := {f | ∀ᵐ x ∂μ, F.P x (f x) = f x}
      zero_mem' := by
        change ∀ᵐ x ∂μ, F.P x ((0 : Lp H 2 μ) x) = (0 : Lp H 2 μ) x
        filter_upwards [Lp.coeFn_zero H 2 μ] with x hx
        rw [hx, Pi.zero_apply, map_zero]
      add_mem' := by
        intro f g hf hg
        change ∀ᵐ x ∂μ, F.P x (f x) = f x at hf
        change ∀ᵐ x ∂μ, F.P x (g x) = g x at hg
        change ∀ᵐ x ∂μ, F.P x ((f + g) x) = (f + g) x
        filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd hfx hgx
        rw [hadd, Pi.add_apply, map_add, hfx, hgx]
      smul_mem' := by
        intro c f hf
        change ∀ᵐ x ∂μ, F.P x (f x) = f x at hf
        change ∀ᵐ x ∂μ, F.P x ((c • f) x) = (c • f) x
        filter_upwards [Lp.coeFn_smul c f, hf] with x hsmul hfx
        rw [hsmul, Pi.smul_apply, map_smul, hfx] }
  refine ⟨S, ?_, fun _ => Iff.rfl, ?_⟩
  · apply IsSeqClosed.isClosed
    intro u f hu hlim
    obtain ⟨subseq, -, hsubseq⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hfixed : ∀ᵐ x ∂μ, ∀ n : ℕ, F.P x (u (subseq n) x) = u (subseq n) x :=
      ae_all_iff.mpr (fun n => hu (subseq n))
    change ∀ᵐ x ∂μ, F.P x (f x) = f x
    filter_upwards [hsubseq, hfixed] with x hlimx hfixedx
    have hprojected : Tendsto (fun n => F.P x (u (subseq n) x)) atTop (𝓝 (F.P x (f x))) :=
      ((F.P x).continuous.tendsto (f x)).comp hlimx
    exact tendsto_nhds_unique (hprojected.congr hfixedx) hlimx
  · intro f g
    exact L2.inner_def (𝕜 := ℂ) (f : Lp H 2 μ) (g : Lp H 2 μ)
