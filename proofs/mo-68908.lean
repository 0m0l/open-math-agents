import OMAStatements.S_mo_68908
import Mathlib

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68908.main) := by
  intro h
  have hD := h ∅ Bornology.isBounded_empty
  have hsub : OMA.S_mo_68908.complexFourierSpan ∅ = ⊥ := by
    unfold OMA.S_mo_68908.complexFourierSpan
    rw [Submodule.span_eq_bot]
    rintro _ ⟨f, ⟨a, b, -, -, hb, hf⟩, rfl⟩
    have hb0 : ∀ y, b y = 0 := by
      intro y
      by_contra hy
      exact hb (subset_tsupport b hy)
    have hf0 : f = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      refine hf.trans (Filter.Eventually.of_forall fun x => ?_)
      simp [hb0]
    subst hf0
    rw [← norm_eq_zero, MeasureTheory.Lp.norm_fourier_eq, norm_zero]
  rw [hsub] at hD
  have hball : MeasurableSet (Metric.ball (0 : OMA.S_mo_68908.Space) 1) := measurableSet_ball
  have hfin : volume (Metric.ball (0 : OMA.S_mo_68908.Space) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : volume (Metric.ball (0 : OMA.S_mo_68908.Space) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume _ one_pos).ne'
  set g : OMA.S_mo_68908.L2Space := indicatorConstLp 2 hball hfin (1 : ℂ) with hg
  have hg0 : g ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [hg, norm_indicatorConstLp (by norm_num) (by norm_num)] at this
    simp at this
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at this
    rcases this with h1 | h1
    · exact hpos h1
    · exact hfin h1
  have hcl : g ∈ closure ((⊥ : Submodule ℂ OMA.S_mo_68908.L2Space) : Set OMA.S_mo_68908.L2Space) :=
    hD.closure_eq ▸ Set.mem_univ g
  rw [Submodule.bot_coe, closure_singleton] at hcl
  exact hg0 hcl
