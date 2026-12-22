import OMAReductions.R_Erdos782_erdos_782_parts_i_R1

/-! Proof of H1. -/

private lemma nat_sq_sub_sq {a b : ℕ} (h : b ≤ a) :
    (a - b) * (a + b) = a ^ 2 - b ^ 2 := by
  zify [h, Nat.pow_le_pow_left h 2]
  ring

theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_i_R1.H1 := by
  rintro ⟨C, hC, hr⟩
  refine ⟨C, hC, fun k => ?_⟩
  by_cases hk : k < 2
  · exact ⟨fun _ => 0, 1, by omega, fun i _ => ⟨0, by norm_num⟩, fun i hi => by omega⟩
  obtain ⟨r, hmono, hdiam⟩ := hr k (by omega)
  have hs (i : ℕ) (h : i + 1 < k) : r ⟨i, by omega⟩ < r ⟨i + 1, h⟩ :=
    hmono _ _ (by simp [Fin.lt_def])
  let g : Fin (k - 1) → ℕ := fun i => r ⟨i.1 + 1, by omega⟩ ^ 2 - r ⟨i.1, by omega⟩ ^ 2
  obtain ⟨j₀, -, hj₀_min⟩ := Finset.exists_min_image Finset.univ g
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hd_pos : 0 < g j₀ := by
    have := Nat.pow_lt_pow_left (hs j₀.1 (by omega)) (two_ne_zero)
    show 0 < r ⟨j₀.1 + 1, by omega⟩ ^ 2 - r ⟨j₀.1, by omega⟩ ^ 2
    omega
  refine ⟨fun i => if hi : i < k then r ⟨i, hi⟩ ^ 2 else 0, g j₀, hd_pos, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [hi, dite_true, Set.mem_ofPred_eq]
    exact ⟨r ⟨i, hi⟩, by ring⟩
  · have hi0 : i < k := by omega
    simp only [hi0, hi, dite_true]
    have hri := hs i hi
    have hlo : g j₀ ≤ g ⟨i, by omega⟩ := hj₀_min ⟨i, by omega⟩ (Finset.mem_univ _)
    have hhi_fac := hdiam i j₀.1 hi (by omega)
    rw [nat_sq_sub_sq hri.le, nat_sq_sub_sq (hs j₀.1 (by omega)).le] at hhi_fac
    have h1 : g ⟨i, by omega⟩ = r ⟨i + 1, hi⟩ ^ 2 - r ⟨i, hi0⟩ ^ 2 := rfl
    have h2 : g j₀ = r ⟨j₀.1 + 1, by omega⟩ ^ 2 - r ⟨j₀.1, by omega⟩ ^ 2 := rfl
    omega
