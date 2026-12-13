import OMAStatements.S_mo_491364

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491364.main) := by
  intro h
  let S : (ℂ → ℂ) → (ℂ → ℂ) := fun f z => (deriv f z) ^ 2 - 1
  have hS : ∀ (U V : Set ℂ) (f lam : ℂ → ℂ), IsOpen U → IsOpen V →
      AnalyticOnNhd ℂ lam U → AnalyticOnNhd ℂ f V → Set.MapsTo lam U V →
      (∀ z ∈ U, deriv lam z ≠ 0) → (∀ w ∈ V, deriv f w ≠ 0) →
      ∀ z ∈ U, S (f ∘ lam) z = (deriv lam z) ^ 2 * S f (lam z) + S lam z := by
    intro U V f lam _ _ hlam hf hmaps _ _ z hz
    have hchain : deriv (f ∘ lam) z = deriv f (lam z) * deriv lam z :=
      (((hf _ (hmaps hz)).differentiableAt.hasDerivAt).comp z
        (hlam z hz).differentiableAt.hasDerivAt).deriv
    dsimp only [S]
    rw [hchain]
    ring
  obtain ⟨c, hc⟩ := h S hS
  let f : ℂ → ℂ := fun z => 2 * z
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    intro z _
    exact analyticAt_const.mul analyticAt_id
  have hd : deriv f = fun _ => 2 := by
    funext z
    exact ((hasDerivAt_id z).const_mul (2 : ℂ)).deriv.trans (mul_one _)
  have hzero : OMA.S_mo_491364.schwarzian f 0 = 0 := by
    simp [OMA.S_mo_491364.schwarzian, hd]
  have hc0 := hc Set.univ f isOpen_univ hf (by simp [hd]) 0 (Set.mem_univ _)
  norm_num [S, hd, hzero] at hc0

