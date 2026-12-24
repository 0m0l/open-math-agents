import OMAStatements.S_mo_161038

open OMA.S_mo_161038

namespace OMA.P_mo_161038

lemma sgn {V : Type} (t : Finset V) (h : t.Nonempty) :
    (-1 : ℤ) ^ (t.card - 1) = -(-1) ^ t.card := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h.card_pos
  rw [hk]
  simp [pow_succ]

lemma core {V : Type} [DecidableEq V] (ρ σ : Finset V) (hρ : ρ.Nonempty) :
    ∑ t ∈ Finset.Icc ρ σ, (-1 : ℤ) ^ (t.card - 1) * (-1) ^ (ρ.card - 1) =
      if σ = ρ then 1 else 0 := by
  by_cases hs : ρ ⊆ σ
  · rw [Finset.Icc_eq_image_powerset hs, Finset.sum_image]
    · have key : ∀ A ∈ (σ \ ρ).powerset,
          (-1 : ℤ) ^ ((ρ ∪ A).card - 1) * (-1) ^ (ρ.card - 1) = (-1) ^ A.card := by
        intro A hA
        have hd : Disjoint ρ A :=
          Finset.disjoint_of_subset_right (Finset.mem_powerset.1 hA) Finset.disjoint_sdiff
        have hne : (ρ ∪ A).Nonempty := hρ.mono Finset.subset_union_left
        rw [sgn _ hne, sgn _ hρ, Finset.card_union_of_disjoint hd, pow_add]
        have h1 : ((-1 : ℤ) ^ ρ.card) * (-1) ^ ρ.card = 1 := by
          rw [← mul_pow]; norm_num
        linear_combination ((-1 : ℤ) ^ A.card) * h1
      rw [Finset.sum_congr rfl key, Finset.sum_powerset_neg_one_pow_card]
      by_cases h : σ = ρ
      · subst h
        simp
      · have h' : σ \ ρ ≠ ∅ := by
          intro e
          exact h (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 e) hs)
        simp [h, h']
    · intro A hA B hB hAB
      have hA' : Disjoint ρ A :=
        Finset.disjoint_of_subset_right (Finset.mem_powerset.1 (Finset.mem_coe.1 hA))
          Finset.disjoint_sdiff
      have hB' : Disjoint ρ B :=
        Finset.disjoint_of_subset_right (Finset.mem_powerset.1 (Finset.mem_coe.1 hB))
          Finset.disjoint_sdiff
      have hAB' : ρ ∪ A = ρ ∪ B := hAB
      rw [← Finset.union_sdiff_cancel_left hA', hAB', Finset.union_sdiff_cancel_left hB']
  · rw [Finset.Icc_eq_empty hs, Finset.sum_empty, if_neg]
    rintro rfl
    exact hs (Finset.Subset.refl _)

end OMA.P_mo_161038

theorem OMA.solution : type_of% @OMA.S_mo_161038.main := by
  intro V K x
  classical
  have key : ∀ σ : K.faces, I K (I K (Finsupp.single σ 1)) = Finsupp.single σ 1 := by
    intro σ
    ext ρ
    have hρ : ρ.1.Nonempty := (K.isRelLowerSet_faces ρ.2).1
    simp only [I, Finsupp.linearCombination_single, one_smul, map_sum,
      Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_subtype, Finset.mem_powerset]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (t := Finset.Icc ρ.1 σ.1)
      (g := fun t => (-1 : ℤ) ^ (t.card - 1) * (-1) ^ (ρ.1.card - 1))
      (fun τ _ => τ.1) ?_ ?_ ?_ ?_).trans ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_subtype, Finset.mem_powerset] at hτ
      exact Finset.mem_Icc.2 ⟨hτ.2, hτ.1⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro t ht
      have ht' := Finset.mem_Icc.1 ht
      have hmem : t ∈ K.faces :=
        (K.isRelLowerSet_faces σ.2).2 ht'.2 (hρ.mono ht'.1)
      refine ⟨⟨t, hmem⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_subtype, Finset.mem_powerset]
      exact ⟨ht'.2, ht'.1⟩
    · intro τ _
      rfl
    · rw [OMA.P_mo_161038.core _ _ hρ]
      by_cases h : σ = ρ
      · subst h
        simp
      · have h' : σ.1 ≠ ρ.1 := fun e => h (Subtype.ext e)
        simp [h, h', Ne.symm h, Ne.symm h']
  have hII : (I K).comp (I K) = LinearMap.id := Finsupp.lhom_ext fun a b => by
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← Finsupp.smul_single_one, map_smul,
      map_smul, key]
  exact LinearMap.congr_fun hII x
