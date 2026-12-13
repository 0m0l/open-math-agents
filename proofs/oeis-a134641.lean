import OMAStatements.S_oeis_a134641

open OMA.S_oeis_a134641 in
theorem OMA.solution : type_of% @OMA.S_oeis_a134641.main := by
  intro p hp
  constructor
  · rintro ⟨b, hb, σ, hσ⟩
    have h1 : ∑ i : Fin b, ((σ i : Fin b) : ℕ) = ∑ i : Fin b, (i : ℕ) :=
      Equiv.sum_comp σ (fun i : Fin b => (i : ℕ))
    have h2 : ∑ i : Fin b, (i : ℕ) = ∑ i ∈ Finset.range b, i :=
      Fin.sum_univ_eq_sum_range (fun i => i) b
    have hS : (∑ i : Fin b, ((σ i : Fin b) : ℕ)) * 2 = b * (b - 1) := by
      rw [h1, h2]
      exact Finset.sum_range_id_mul_two b
    have hlow : (∑ i : Fin b, ((σ i : Fin b) : ℕ)) ≤ p := by
      rw [hσ]
      apply Finset.sum_le_sum
      intro i _
      have := Nat.one_le_pow (i : ℕ) b (by omega)
      nlinarith
    have hb1 : ((b : ℕ) : ZMod (b - 1)) = 1 := by
      have h0 : ((b - 1 : ℕ) : ZMod (b - 1)) = 0 := ZMod.natCast_self _
      have h3 : ((b : ℕ) : ZMod (b - 1)) = ((b - 1 : ℕ) : ZMod (b - 1)) + 1 := by
        rw [← Nat.cast_succ]
        congr 1
        omega
      rw [h3, h0, zero_add]
    have hmod : p ≡ (∑ i : Fin b, ((σ i : Fin b) : ℕ)) [MOD b - 1] := by
      change p % (b - 1) = _ % (b - 1)
      rw [← ZMod.natCast_eq_natCast_iff', hσ]
      push_cast
      simp [hb1]
    generalize (∑ i : Fin b, ((σ i : Fin b) : ℕ)) = S at hS hlow hmod
    have hd : (b - 1) ∣ 2 * p := ((hmod.mul_left 2).dvd_iff (dvd_refl _)).mpr (by
      rw [mul_comm 2, hS]
      exact dvd_mul_left _ _)
    have key : b = 2 ∨ b = 3 := by
      have hb2 : 2 ≤ b := by
        by_contra! h
        rw [show b = 1 by omega] at hS hmod
        simp [Nat.ModEq] at hS hmod
        exact hp.ne_zero (hmod.trans hS)
      by_contra! h
      have hb4 : 4 ≤ b := by omega
      have hlt : b - 1 < p := by nlinarith [show 3 ≤ b - 1 by omega]
      have hcop : (b - 1).Coprime p :=
        ((hp.coprime_iff_not_dvd).mpr (fun h => (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) h))).symm
      have := Nat.le_of_dvd (by decide : 0 < 2) (hcop.dvd_of_dvd_mul_right hd)
      omega
    rcases key with rfl | rfl
    · have h0 := (σ 0).isLt
      have h1' := (σ 1).isLt
      have hne : (σ 0 : ℕ) ≠ σ 1 := fun h => (σ.injective.ne (by decide : (0 : Fin 2) ≠ 1)) (Fin.ext h)
      simp [Fin.sum_univ_two] at hσ
      have := hp.two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · have h0 := (σ 0).isLt
      have h1' := (σ 1).isLt
      have h2' := (σ 2).isLt
      have hne1 : (σ 0 : ℕ) ≠ σ 1 := fun h => (σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (Fin.ext h)
      have hne2 : (σ 0 : ℕ) ≠ σ 2 := fun h => (σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)) (Fin.ext h)
      have hne3 : (σ 1 : ℕ) ≠ σ 2 := fun h => (σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)) (Fin.ext h)
      simp [Fin.sum_univ_three] at hσ
      have hcases : p = 21 ∨ p = 15 ∨ p = 19 ∨ p = 7 ∨ p = 11 ∨ p = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | decide
        | (exfalso; norm_num at hp)
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by norm_num, 1, rfl⟩
    · exact ⟨3, by norm_num, Equiv.swap 0 2, rfl⟩
    · exact ⟨3, by norm_num, Equiv.swap 0 1 * Equiv.swap 1 2, rfl⟩
    · exact ⟨3, by norm_num, Equiv.swap 0 2 * Equiv.swap 1 2, rfl⟩
    · exact ⟨3, by norm_num, Equiv.swap 0 1, rfl⟩
