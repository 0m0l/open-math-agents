import OMAStatements.S_mo_223350

/-!
Source: https://mathoverflow.net/questions/223350
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the simplest representation-theoretic vanishing theorem, proved by the averaging (Matsushima-type) argument: for a finite group G and any complex representation V, every 1-cocycle is a coboundary, i.e. H^1(G, V) = 0. Garland and Matsushima vanishing for discrete subgroups of Lie or p-adic groups, and any comparison with Kodaira vanishing, are not formalized.
-/

open OMA.S_mo_223350

theorem OMA.solution : type_of% @OMA.S_mo_223350.main := by
  intro G V _ _ _ _ ρ c hc
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨-((Fintype.card G : ℂ)⁻¹ • ∑ h, c h), fun g => ?_⟩
  have h1 : ∑ h, c (g * h) = ∑ h, c h := Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have h2 : ∑ h, c (g * h) = (Fintype.card G : ℂ) • c g + ρ g (∑ h, c h) := by
    simp only [hc, Finset.sum_add_distrib, map_sum, Finset.sum_const, Finset.card_univ]
    rw [Nat.cast_smul_eq_nsmul]
  have h3 : (Fintype.card G : ℂ) • c g = ∑ h, c h - ρ g (∑ h, c h) := by
    rw [eq_sub_iff_add_eq]; exact h2.symm.trans h1
  have h4 : c g = (Fintype.card G : ℂ)⁻¹ • (∑ h, c h - ρ g (∑ h, c h)) := by
    rw [← h3, smul_smul, inv_mul_cancel₀ hN, one_smul]
  rw [h4, map_neg, map_smul, smul_sub]; abel
