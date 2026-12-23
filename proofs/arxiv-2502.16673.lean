import OMAStatements.S_arxiv_2502_16673
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16673.main := by
  intro ψ γ hcont hlim hmono ζ
  have h1 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ψ (γ (ζ - 1)) η < ζ :=
    (hlim (ζ - 1)).eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ζ < ψ (γ (ζ + 1)) η :=
    (hlim (ζ + 1)).eventually (lt_mem_nhds (by linarith))
  have h3 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), η ∈ ({0}ᶜ : Set ℝ) := eventually_mem_nhdsWithin
  have hle : γ (ζ - 1) ≤ γ (ζ + 1) := hmono (by linarith)
  have hgood : ∀ᶠ η in 𝓝[≠] (0 : ℝ), η ≠ 0 ∧
      ∃ g, g ∈ Set.Icc (γ (ζ - 1)) (γ (ζ + 1)) ∧ ψ g η = ζ := by
    filter_upwards [h1, h2, h3] with η ha hb hη
    refine ⟨Set.mem_compl_singleton_iff.mp hη, ?_⟩
    have hc : ContinuousOn (fun g => ψ g η) (Set.Icc (γ (ζ - 1)) (γ (ζ + 1))) :=
      ContinuousOn.comp (f := fun g : ℝ => (g, η)) hcont
        (Continuous.continuousOn (by fun_prop))
        (fun g _ => Set.mk_mem_prod (Set.mem_univ _) hη)
    have h4 := intermediate_value_Icc hle hc
    obtain ⟨g, hg, hgζ⟩ := h4 ⟨ha.le, hb.le⟩
    exact ⟨g, hg, hgζ⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[≠] (0 : ℝ)) := by
    refine ⟨fun n => 1 / ((n : ℝ) + 1), ?_⟩
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0)
  have hev := hu.eventually hgood
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hall : ∀ n : ℕ, ∃ g, g ∈ Set.Icc (γ (ζ - 1)) (γ (ζ + 1)) ∧ ψ g (u (n + N)) = ζ :=
    fun n => (hN (n + N) (Nat.le_add_left N n)).2
  choose gs hgs1 hgs2 using hall
  refine ⟨gs, fun n => u (n + N), ⟨max |γ (ζ - 1)| |γ (ζ + 1)|, ?_⟩,
    fun t => (hN (t + N) (Nat.le_add_left N t)).1, ?_, hgs2⟩
  · intro t
    exact abs_le_max_abs_abs (hgs1 t).1 (hgs1 t).2
  · have h0 : Tendsto u atTop (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
    exact h0.comp (tendsto_add_atTop_nat N)
