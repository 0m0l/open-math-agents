import OMAStatements.S_mo_450502
import Mathlib

-- Problem: mo-450502
-- Upstream: https://mathoverflow.net/questions/450502
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_450502.main := by
  intro t b₁ b₂ f g _ hlt hf hg heq s hs
  have rev (u : ℝ → ℝ) (b : ℝ → ℝ → ℝ)
      (hu : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt u (b x (u x)) x)
      (x : ℝ) (hx : x ∈ Set.Icc (-t) 0) :
      HasDerivAt (fun y => u (-y)) (-(b (-x) (u (-x)))) x := by
    have hm : -x ∈ Set.Icc (0 : ℝ) t :=
      ⟨neg_nonneg.mpr hx.2, neg_le.mp hx.1⟩
    simpa [Function.comp_def] using
      (hu (-x) hm).comp x (hasDerivAt_id' x).neg
  have cmp := image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun x => g (-x)) (f' := fun x => -(b₂ (-x) (g (-x))))
    (B := fun x => f (-x)) (B' := fun x => -(b₁ (-x) (f (-x))))
    (a := -t) (b := 0)
    (fun x hx => (rev g b₂ hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (rev g b₂ hg x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simpa only [neg_neg] using heq.ge)
    (fun x hx => (rev f b₁ hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (rev f b₁ hf x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by
      intro x _ h
      rw [h]
      exact neg_lt_neg (hlt _ _))
  simpa only [neg_neg] using cmp (x := -s) ⟨neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩
