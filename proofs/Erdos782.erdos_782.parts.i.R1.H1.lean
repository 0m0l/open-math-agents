import OMAReductions.R_Erdos782_erdos_782_parts_i_R1

/-! Proof of H1. -/

private lemma nat_sq_sub_sq {a b : ℕ} (h : b ≤ a) :
    (a - b) * (a + b) = a ^ 2 - b ^ 2 := by
  have hb2 : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h 2
  zify [h, hb2]
  ring

theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_i_R1.H1 := by
  rintro ⟨C, hC, hr⟩
  refine ⟨C, hC, fun k => ?_⟩
  by_cases hk : k < 2
  · refine ⟨fun _ => 0, 1, by omega, fun i _ => ⟨0, by norm_num⟩, fun i hi => by omega⟩
  have hk2 : 2 ≤ k := by omega
  obtain ⟨r, hmono, hdiam⟩ := hr k hk2
  let g : Fin (k - 1) → ℕ := fun i => r ⟨i.1 + 1, by omega⟩ ^ 2 - r ⟨i.1, by omega⟩ ^ 2
  have hne : (Finset.univ : Finset (Fin (k - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, -, hj₀_min⟩ := Finset.exists_min_image Finset.univ g hne
  let d := g j₀
  have hd_pos : 0 < d := by
    have hlt : r ⟨j₀.1, by omega⟩ < r ⟨j₀.1 + 1, by omega⟩ :=
      hmono ⟨j₀.1, by omega⟩ ⟨j₀.1 + 1, by omega⟩ (by simp [Fin.lt_def])
    have hsq : r ⟨j₀.1, by omega⟩ ^ 2 < r ⟨j₀.1 + 1, by omega⟩ ^ 2 :=
      Nat.pow_lt_pow_left hlt (by omega)
    show 0 < r ⟨j₀.1 + 1, by omega⟩ ^ 2 - r ⟨j₀.1, by omega⟩ ^ 2
    omega
  refine ⟨fun i => if hi : i < k then r ⟨i, hi⟩ ^ 2 else 0, d, hd_pos, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_true, Set.mem_ofPred_eq]
    exact ⟨r ⟨i, hi⟩, by ring⟩
  · intro i hi
    have hi0 : i < k := by omega
    simp only [hi0, hi, dite_true]
    have hri : r ⟨i, hi0⟩ < r ⟨i + 1, hi⟩ :=
      hmono ⟨i, hi0⟩ ⟨i + 1, hi⟩ (by simp [Fin.lt_def])
    have hrj : r ⟨j₀.1, by omega⟩ < r ⟨j₀.1 + 1, by omega⟩ :=
      hmono ⟨j₀.1, by omega⟩ ⟨j₀.1 + 1, by omega⟩ (by simp [Fin.lt_def])
    have hri2 : r ⟨i, hi0⟩ ^ 2 ≤ r ⟨i + 1, hi⟩ ^ 2 :=
      Nat.pow_le_pow_left (le_of_lt hri) 2
    have hlo : d ≤ g ⟨i, by omega⟩ := hj₀_min ⟨i, by omega⟩ (Finset.mem_univ _)
    have hhi_fac := hdiam i j₀.1 hi (by omega)
    rw [nat_sq_sub_sq (le_of_lt hri), nat_sq_sub_sq (le_of_lt hrj)] at hhi_fac
    have hg_eq : g ⟨i, by omega⟩ = r ⟨i + 1, hi⟩ ^ 2 - r ⟨i, hi0⟩ ^ 2 := rfl
    have hd_eq : d = r ⟨j₀.1 + 1, by omega⟩ ^ 2 - r ⟨j₀.1, by omega⟩ ^ 2 := rfl
    omega
