import OMAStatements.S_mo_177534

theorem OMA.solution : type_of% @OMA.S_mo_177534.main := by
  intro G k V _ N hN _ _ _ ρ hirr ⟨v₀, hv₀, hfix₀⟩
  let W : Submodule k V :=
    { carrier := {v : V | ∀ n ∈ N, ρ n v = v}
      zero_mem' := fun n _ => map_zero (ρ n)
      add_mem' := fun {a b} ha hb n hn => by
        rw [map_add, ha n hn, hb n hn]
      smul_mem' := fun c {a} ha n hn => by
        rw [map_smul, ha n hn] }
  have hWinv : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
    intro g w hw n hn
    have hconj : g⁻¹ * n * g ∈ N := by
      simpa [mul_assoc] using hN.conj_mem' n hn g
    have h1 : ρ n (ρ g w) = (ρ g * ρ (g⁻¹ * n * g)) w := by
      change (ρ n * ρ g) w = (ρ g * ρ (g⁻¹ * n * g)) w
      rw [← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
    rw [h1]
    change ρ g (ρ (g⁻¹ * n * g) w) = ρ g w
    rw [hw _ hconj]
  have hWtop : W = ⊤ := by
    rcases hirr W hWinv with hbot | htop
    · exfalso
      have hv0W : v₀ ∈ W := hfix₀
      rw [hbot, Submodule.mem_bot] at hv0W
      exact hv₀ hv0W
    · exact htop
  have htriv : ∀ n ∈ N, ∀ v : V, ρ n v = v := by
    intro n hn v
    have hvW : v ∈ W := hWtop.symm ▸ Submodule.mem_top
    exact hvW n hn
  refine ⟨htriv, ?_⟩
  have hker : ∀ n ∈ N, ρ n = 1 := by
    intro n hn
    ext v
    exact htriv n hn v
  exact ⟨QuotientGroup.lift N ρ hker, fun _ => rfl⟩
