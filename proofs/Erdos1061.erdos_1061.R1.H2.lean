import OMAReductions.R_Erdos1061_erdos_1061_R1

open ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos1061_erdos_1061_R1.H2 := ⟨1 / 36, by norm_num, Filter.eventually_atTop.2 ⟨36, fun x hx => by
  have s (m : ℕ) : sigma 1 (6 * m + 1) + sigma 1 (12 * m + 2) = sigma 1 (6 * m + 1 + (12 * m + 2)) := by
    rw [show 6 * m + 1 + (12 * m + 2) = 3 * (6 * m + 1) by ring, show 12 * m + 2 = 2 * (6 * m + 1) by ring,
      isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_iff_not_dvd.2 (by omega)),
      isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_three.coprime_iff_not_dvd.2 (by omega)),
      show sigma 1 2 = 3 by rw [sigma_one_apply]; decide, show sigma 1 3 = 4 by rw [sigma_one_apply]; decide]
    ring
  have C := Finset.card_le_card_of_injOn (s := Finset.range ⌊x / 18⌋₊) (t := (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun (a, b) ↦ a + b ≤ x ∧ sigma 1 a + sigma 1 b = sigma 1 (a + b)) (fun m => (6 * m + 1, 12 * m + 2)) (fun m hm => by
    have := (Nat.cast_le (α := ℝ).2 (Finset.mem_range.1 hm)).trans (Nat.floor_le (by positivity))
    push_cast at this
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨⟨⟨by omega, Nat.le_floor (by push_cast; linarith)⟩, by omega, Nat.le_floor (by push_cast; linarith)⟩, by push_cast; linarith, s m⟩) fun _ _ _ _ h => by simp at h; omega
  rw [Finset.card_range] at C
  have := Nat.lt_floor_add_one (x / 18)
  have : (⌊x / 18⌋₊ : ℝ) ≤ Erdos1061.S x := by exact_mod_cast C
  rw [le_div_iff₀ (by linarith)]
  linarith⟩⟩
