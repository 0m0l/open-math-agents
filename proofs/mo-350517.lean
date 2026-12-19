import OMAStatements.S_mo_350517

theorem OMA.solution : type_of% @OMA.S_mo_350517.main := by
  intro ΩX Ω0 _ _ dX del delBar Fp iStar rStar hdel2 hi_chain hr_chain hir k ω η₁ σ hη₁ hFp hddbar
  let η₀ : Ω0 (k + 1) := del k σ
  have hd0_η₀ : del (k + 1) η₀ + delBar (k + 1) η₀ = iStar (k + 1 + 1) ω := by
    dsimp only [η₀]
    rw [hdel2 k σ, zero_add, hddbar]
  let η : ΩX (k + 1) := η₁ - rStar (k + 1) (iStar (k + 1) η₁ - η₀)
  have hdη : dX (k + 1) η = ω := by
    dsimp only [η]
    rw [map_sub, hη₁, hr_chain (k + 1), map_sub, map_sub]
    have hdiff : (del (k + 1) (iStar (k + 1) η₁) - del (k + 1) η₀) +
        (delBar (k + 1) (iStar (k + 1) η₁) - delBar (k + 1) η₀) = 0 := by
      have h1 : del (k + 1) (iStar (k + 1) η₁) + delBar (k + 1) (iStar (k + 1) η₁) =
          iStar (k + 1 + 1) ω := by
        rw [hi_chain (k + 1) η₁, hη₁]
      calc (del (k + 1) (iStar (k + 1) η₁) - del (k + 1) η₀) +
              (delBar (k + 1) (iStar (k + 1) η₁) - delBar (k + 1) η₀)
          = (del (k + 1) (iStar (k + 1) η₁) + delBar (k + 1) (iStar (k + 1) η₁)) -
              (del (k + 1) η₀ + delBar (k + 1) η₀) := by
            rw [sub_add_sub_comm]
        _ = iStar (k + 1 + 1) ω - iStar (k + 1 + 1) ω := by rw [h1, hd0_η₀]
        _ = 0 := sub_self _
    rw [hdiff, map_zero, sub_zero]
  have hiη : iStar (k + 1) η = del k σ := by
    dsimp only [η, η₀]
    rw [map_sub, hir (k + 1), sub_sub_cancel]
  have hFpη : iStar (k + 1) η ∈ Fp (k + 1) := by
    rw [hiη]
    exact hFp
  refine ⟨η, hdη, hFpη, hiη, ?_⟩
  intro η'
  constructor
  · rintro ⟨hd', hFp'⟩
    refine ⟨by rw [map_sub, hd', hdη, sub_self], ?_⟩
    rw [map_sub]
    exact (Fp (k + 1)).sub_mem hFp' hFpη
  · rintro ⟨hd0, hFp0⟩
    rw [map_sub] at hd0 hFp0
    refine ⟨by rw [sub_eq_zero.mp hd0, hdη], ?_⟩
    have hadd := (Fp (k + 1)).add_mem hFp0 hFpη
    rwa [sub_add_cancel] at hadd
