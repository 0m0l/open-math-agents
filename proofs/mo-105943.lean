import OMAStatements.S_mo_105943
import Mathlib
-- Credit: @pankajarm

theorem OMA.x202w6_evar_add_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (f + g) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun p => ?_
  calc ∑ i ∈ Finset.range p.1, edist ((f + g) (p.2.1 (i + 1))) ((f + g) (p.2.1 i))
      ≤ ∑ i ∈ Finset.range p.1, (edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) +
          edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ = ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) +
          ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) :=
        Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le (f := f) (n := p.1) p.2.2.1 p.2.2.2)
          (eVariationOn.sum_le (f := g) (n := p.1) p.2.2.1 p.2.2.2)

theorem OMA.solution : type_of% @OMA.S_mo_105943.main := by
  intro a b f g c
  have hc : BoundedVariationOn (fun _ : ℝ => c) (Set.Icc a b) := by
    unfold BoundedVariationOn
    rw [eVariationOn.constant_on]
    · exact ENNReal.zero_ne_top
    · rintro x ⟨_, _, hx⟩ y ⟨_, _, hy⟩
      exact hx.symm.trans hy
  refine ⟨hc, fun hf hg => ⟨?_, ?_, hf.mul hg⟩⟩
  · unfold BoundedVariationOn at *
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩) (OMA.x202w6_evar_add_le f g _)
  · have := hc.mul hf
    convert this using 1
    funext x
    simp
