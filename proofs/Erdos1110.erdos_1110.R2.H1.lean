import OMAReductions.R_Erdos1110_erdos_1110_R2

-- Step Erdos1110.erdos_1110.R2.H1: hypothesis H1 of reduction Erdos1110.erdos_1110.R2
-- Credit: @circular-reference-101

/-- A non-unit element of `Γ(p, q)` is at least `q`, and if it involves `p` it is at least `p`. -/
theorem erdos1110_gamma {p q x : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hx : x ∈ Erdos246.Gamma p q) :
    x = 1 ∨ p ≤ x ∨ ∃ l, 1 ≤ l ∧ x = q ^ l := by
  obtain ⟨k, l, rfl⟩ := hx
  rcases k with _ | k
  · rcases l with _ | l
    · left; simp
    · right; right; exact ⟨l + 1, by omega, by simp⟩
  · right; left
    have h1 : p ≤ p ^ (k + 1) := Nat.le_self_pow (by omega) p
    have h2 : 1 ≤ q ^ l := Nat.one_le_pow _ _ (by omega)
    calc p ≤ p ^ (k + 1) := h1
      _ ≤ p ^ (k + 1) * q ^ l := Nat.le_mul_of_pos_right _ h2

theorem erdos1110_elem_le {s : Finset ℕ} {n x : ℕ} (hsum : s.sum id = n) (hx : x ∈ s) : x ≤ n := by
  rw [← hsum]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx

theorem OMA.solution : OMA.R_Erdos1110_erdos_1110_R2.H1 := by
  intro p q hqp hq hco hne
  by_cases hq2 : q = 2
  · subst hq2
    have hpodd : p % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ Nat.gcd p 2 := Nat.dvd_gcd (by omega) (dvd_refl 2)
      rw [hco] at h2
      omega
    have hp5 : 5 ≤ p := by
      by_contra h
      exact hne ⟨by omega, rfl⟩
    refine ⟨3, ?_⟩
    rintro ⟨s, hs, hanti, hsum⟩
    have hmem : ∀ y ∈ s, y = 1 ∨ y = 2 := by
      intro y hy
      have hle := erdos1110_elem_le hsum hy
      rcases erdos1110_gamma (le_refl 2) hqp (hs (Finset.mem_coe.mpr hy)) with h | h | ⟨l, hl, hyl⟩
      · left; exact h
      · omega
      · rcases l with _ | _ | l
        · omega
        · right; simpa using hyl
        · have h4 : 4 ≤ y := by
            rw [hyl]
            exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
    by_cases h1 : 1 ∈ s
    · have hs1 : s = {1} := by
        ext y
        simp only [Finset.mem_singleton]
        constructor
        · intro hy
          by_contra hne1
          exact hanti (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr hy) (Ne.symm hne1) (one_dvd y)
        · rintro rfl; exact h1
      rw [hs1] at hsum
      simp at hsum
    · have hsub : s ⊆ {2} := by
        intro y hy
        rcases hmem y hy with rfl | rfl
        · exact absurd hy h1
        · simp
      have := Finset.sum_le_sum_of_subset (f := id) hsub
      rw [hsum, Finset.sum_singleton] at this
      exact absurd this (by decide)
  · have hq3 : 3 ≤ q := by omega
    refine ⟨2, ?_⟩
    rintro ⟨s, hs, hanti, hsum⟩
    have hsub : s ⊆ {1} := by
      intro y hy
      have hle := erdos1110_elem_le hsum hy
      rcases erdos1110_gamma (by omega) hqp (hs (Finset.mem_coe.mpr hy)) with h | h | ⟨l, hl, hyl⟩
      · simp [h]
      · omega
      · have : q ≤ q ^ l := Nat.le_self_pow (by omega) q
        omega
    have := Finset.sum_le_sum_of_subset (f := id) hsub
    rw [hsum, Finset.sum_singleton] at this
    exact absurd this (by decide)
