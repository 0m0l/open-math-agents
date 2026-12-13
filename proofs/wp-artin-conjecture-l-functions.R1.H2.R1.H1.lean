import OMAReductions.R_wp_artin_conjecture_l_functions_R1_H2_R1

-- Step wp-artin-conjecture-l-functions.R1.H2.R1.H1: hypothesis H1 of reduction wp-artin-conjecture-l-functions.R1.H2.R1
-- Credit: @PhantasticUniverse

namespace ArtinH2R1H1

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions

private lemma six_le_card_of_nonabelian {G : Type*} [Group G] [Fintype G]
    (hnonab : ∃ g h : G, g * h ≠ h * g) : 6 ≤ Fintype.card G := by
  classical
  obtain ⟨g, h, hgh⟩ := hnonab
  have hg1 : g ≠ 1 := by rintro rfl; simp at hgh
  have hh1 : h ≠ 1 := by rintro rfl; simp at hgh
  have hne : g ≠ h := by rintro rfl; exact hgh rfl
  have hgh1 : g * h ≠ 1 := by
    intro heq
    have hinv : h = g⁻¹ := eq_inv_of_mul_eq_one_right heq
    subst hinv; simp at hgh
  have hhg1 : h * g ≠ 1 := by
    intro heq
    have hinv : g = h⁻¹ := eq_inv_of_mul_eq_one_right heq
    subst hinv; simp at hgh
  have hgh_g : g * h ≠ g := fun heq => hh1 (by simpa using mul_left_cancel (heq.trans (mul_one g).symm))
  have hgh_h : g * h ≠ h := fun heq => hg1 (by simpa using mul_right_cancel (heq.trans (one_mul h).symm))
  have hhg_g : h * g ≠ g := fun heq => hh1 (by simpa using mul_right_cancel (heq.trans (one_mul g).symm))
  have hhg_h : h * g ≠ h := fun heq => hg1 (by simpa using mul_left_cancel (heq.trans (mul_one h).symm))
  let s : Finset G := {1, g, h, g * h, h * g}
  have hs_card : s.card = 5 := by
    simp only [s]
    rw [Finset.card_insert_of_notMem (by simp [hg1.symm, hh1.symm, hgh1.symm, hhg1.symm]),
        Finset.card_insert_of_notMem (by simp [hne, hgh_g.symm, hhg_g.symm]),
        Finset.card_insert_of_notMem (by simp [hgh_h.symm, hhg_h.symm]),
        Finset.card_pair hgh]
  have h5 : 5 ≤ Fintype.card G := by
    rw [← hs_card]; exact Finset.card_le_univ s
  by_contra hlt
  have hcard5 : Fintype.card G = 5 := by omega
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcyc : IsCyclic G := isCyclic_of_prime_card (p := 5) (by rwa [Nat.card_eq_fintype_card])
  obtain ⟨x, hx⟩ := hcyc
  obtain ⟨m, rfl⟩ := hx g
  obtain ⟨n, rfl⟩ := hx h
  exact hgh (zpow_mul_comm x m n)

theorem schur_nonabelian_six : OMA.R_wp_artin_conjecture_l_functions_R1_H2_R1.H1 := by
  intro K M _ _ _ _ _ _ _ ρ hirr
  have hnonab : ∃ g h : M ≃ₐ[K] M, g * h ≠ h * g := by
    by_contra hab
    push_neg at hab
    have hscalar : ∀ g : M ≃ₐ[K] M, ∃ μ : ℂ, ∀ v : Fin 2 → ℂ, ρ g v = μ • v := by
      intro g
      have hfin : 0 < Module.finrank ℂ (Fin 2 → ℂ) := by
        rw [Module.finrank_fin_fun]; omega
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (ρ g)
      let W : Submodule ℂ (Fin 2 → ℂ) := Module.End.eigenspace (ρ g) μ
      have hW_inv : ∀ h : M ≃ₐ[K] M, ∀ v ∈ W, ρ h v ∈ W := by
        intro h v hv
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        have hcomm : ρ g (ρ h v) = ρ h (ρ g v) := by
          change (ρ g * ρ h) v = (ρ h * ρ g) v
          rw [← map_mul, ← map_mul, hab g h]
        rw [hcomm, hv, map_smul]
      have hW_ne_bot : W ≠ ⊥ := hμ
      have hW_top : W = ⊤ := (hirr.2 W hW_inv).resolve_left hW_ne_bot
      refine ⟨μ, fun v => ?_⟩
      have hv : v ∈ W := by rw [hW_top]; trivial
      exact Module.End.mem_eigenspace_iff.mp hv
    -- 1-dimensional line `ℂ ∙ e₀` is G-invariant, contradicting irreducibility!
    let e₀ : Fin 2 → ℂ := Pi.single (0 : Fin 2) (1 : ℂ)
    let e₁ : Fin 2 → ℂ := Pi.single (1 : Fin 2) (1 : ℂ)
    let L : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {e₀}
    have hL_inv : ∀ g : M ≃ₐ[K] M, ∀ v ∈ L, ρ g v ∈ L := by
      intro g v hv
      obtain ⟨μ, hμ⟩ := hscalar g
      rw [hμ v]
      exact L.smul_mem μ hv
    have hL_ne_bot : L ≠ ⊥ := by
      intro hbot
      have he0 : e₀ ∈ L := Submodule.subset_span (Set.mem_singleton e₀)
      rw [hbot, Submodule.mem_bot] at he0
      have := congrFun he0 0
      simp [e₀] at this
    have hL_ne_top : L ≠ ⊤ := by
      intro htop
      have he1 : e₁ ∈ L := by rw [htop]; trivial
      rw [Submodule.mem_span_singleton] at he1
      obtain ⟨c, hc⟩ := he1
      have := congrFun hc 1
      simp [e₀, e₁] at this
    rcases hirr.2 L hL_inv with h | h
    · exact hL_ne_bot h
    · exact hL_ne_top h
  refine ⟨hnonab, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact six_le_card_of_nonabelian hnonab

end ArtinH2R1H1

theorem OMA.solution : OMA.R_wp_artin_conjecture_l_functions_R1_H2_R1.H1 :=
  ArtinH2R1H1.schur_nonabelian_six
