import OMAStatements.S_mo_330494

theorem OMA.solution : type_of% @OMA.S_mo_330494.main := by
  intro Γ _ _ V _ _ ρ Δ hcomm
  have hcard_pos : (0 : ℝ) < (Fintype.card Γ : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Γ)
  have hcard_ne : (Fintype.card Γ : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsum : ∀ (s : Finset Γ) (v : V), (∑ g ∈ s, ρ g) v = ∑ g ∈ s, ρ g v := by
    intro s v
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hmem : ∀ v : V, OMA.S_mo_330494.groupAverage ρ v ∈ OMA.S_mo_330494.invariantSubspace ρ := by
    intro v g
    change ρ g (OMA.S_mo_330494.groupAverage ρ v) = OMA.S_mo_330494.groupAverage ρ v
    simp only [OMA.S_mo_330494.groupAverage, LinearMap.smul_apply, hsum, map_smul, map_sum]
    congr 1
    have hmul : ∀ h : Γ, ρ g (ρ h v) = ρ (g * h) v := fun h => by
      rw [map_mul]
      rfl
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
  have hfix : ∀ v : V, v ∈ OMA.S_mo_330494.invariantSubspace ρ →
      OMA.S_mo_330494.groupAverage ρ v = v := by
    intro v hv
    simp only [OMA.S_mo_330494.groupAverage, LinearMap.smul_apply, hsum]
    have hconst : ∀ g : Γ, ρ g v = v := hv
    have hnsmul : ∀ n : ℕ, n • v = (n : ℝ) • v := fun n => by
      induction n with
      | zero => simp
      | succ n ih => simp [add_smul, ih, add_comm]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, hnsmul, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]
  have havg_comm : ∀ v : V,
      Δ (OMA.S_mo_330494.groupAverage ρ v) = OMA.S_mo_330494.groupAverage ρ (Δ v) := by
    intro v
    simp only [OMA.S_mo_330494.groupAverage, LinearMap.smul_apply, hsum, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    exact LinearMap.congr_fun (hcomm g) v
  refine ⟨hmem, hfix, havg_comm, ?_, ?_⟩
  · intro lam
    constructor
    · rintro ⟨h, hinv, hne, heig⟩
      refine ⟨h, heig, ?_⟩
      rwa [hfix h hinv]
    · rintro ⟨h, heig, havg_ne⟩
      refine ⟨OMA.S_mo_330494.groupAverage ρ h, hmem h, havg_ne, ?_⟩
      rw [havg_comm h, ← map_smul, ← map_add, heig, map_zero]
  · intro hspec lam ⟨h, _, hne, heig⟩
    exact hspec lam ⟨h, hne, heig⟩
