import OMAStatements.S_arxiv_2307_06194

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06194.main := by
  intro C _ _ G H F V hVF hex f fT hF hV hfT
  subst hfT
  have hfF : f ≫ F = 0 := by rw [hF, comp_zero]
  have hVf : V ≫ f = 0 := by rw [hV, zero_comp]
  haveI := hex.epi_kernelLift
  have hιf : kernel.ι F ≫ f = 0 := by
    rw [← cancel_epi (kernel.lift F V hVF), comp_zero, ← Category.assoc, kernel.lift_ι]
    exact hVf
  have hg'F : cokernel.desc (kernel.ι F) f hιf ≫ F = 0 := by
    rw [← cancel_epi (cokernel.π (kernel.ι F)), comp_zero, ← Category.assoc, cokernel.π_desc]
    exact hfF
  have h1 : cokernel.π (kernel.ι F) ≫ kernel.lift F (cokernel.desc (kernel.ι F) f hιf) hg'F ≫
      kernel.ι F = f := by
    rw [kernel.lift_ι, cokernel.π_desc]
  refine ⟨⟨kernel.lift F (cokernel.desc (kernel.ι F) f hιf) hg'F, h1⟩, ?_⟩
  have h2 : f ≫ f = (cokernel.π (kernel.ι F) ≫
      kernel.lift F (cokernel.desc (kernel.ι F) f hιf) hg'F ≫ kernel.ι F) ≫ f := by
    rw [h1]
  rw [h2]
  simp only [Category.assoc, hιf, comp_zero]
