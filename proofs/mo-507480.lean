import OMAStatements.S_mo_507480

/-! Reflect the kernel and cokernel along the fully faithful target embedding, then
transport both along the inverse equivalence and the source embedding. -/
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_507480.main := by
  intro C₁ C₂ A₁ A₂ _ _ _ _ _ _ _ _ i₁ i₂ _ _ _ _ _ _ F _ _ hlim hcol S hS
  let K := KernelFork.ofι S.f S.zero
  let Q := CokernelCofork.ofπ S.g S.zero
  let hK : IsLimit K := isLimitOfReflects i₂ ((KernelFork.isLimitMapConeEquiv K i₂).symm hS.fIsKernel)
  let hQ : IsColimit Q := isColimitOfReflects i₂ ((CokernelCofork.isColimitMapCoconeEquiv Q i₂).symm hS.gIsCokernel)
  let T := (S.map F.inverse).map i₁
  let _ := hlim (F.inverse.map S.g)
  let _ := hcol (F.inverse.map S.f)
  have hk := T.exact_and_mono_f_iff_f_is_kernel.mpr ⟨KernelFork.mapIsLimit _ (KernelFork.mapIsLimit K hK F.inverse) i₁⟩
  have hq := T.exact_and_epi_g_iff_g_is_cokernel.mpr ⟨CokernelCofork.mapIsColimit _ (CokernelCofork.mapIsColimit Q hQ F.inverse) i₁⟩
  exact { exact := hk.1, mono_f := hk.2, epi_g := hq.2 }

