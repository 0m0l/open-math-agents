import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R6

-- Step Grimm.grimm_conjecture.R1.H2.R1.H2.R2.H2.R6.H1: hypothesis H1 of reduction Grimm.grimm_conjecture.R1.H2.R1.H2.R2.H2.R6
-- The chosen prime i ↦ p_i is injective on T: a shared prime power a = p^(e p) divides two
-- window values, so either a > z - x (contradiction with a ∣ difference) or both are a·b³, a·c³
-- and the gap a(c³-b³) ≥ 3ab² has cube ≥ (ab³)² ≥ x² > (z-x)³.

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R6.H1 := by
  classical
  intro n k T ⟨x, z, e, hgap, hrange, hp⟩
  have key : ∀ (a u v : ℕ), 0 < a → x ≤ u → v ≤ z → u < v → a ∣ u → a ∣ v →
      (((∃ b : ℕ, u = a * b ^ 3) ∧ (∃ c : ℕ, v = a * c ^ 3)) ∨ z - x < a) → False := by
    intro a u v ha hxu hvz huv hau hav hcase
    rcases hcase with ⟨⟨b, rfl⟩, ⟨c, rfl⟩⟩ | hlarge
    · have hbc : b < c := by
        by_contra hcb0
        have hcb : c ≤ b := Nat.le_of_not_lt hcb0
        have : c ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hcb 3
        have := Nat.mul_le_mul_left a this
        omega
      have hc1 : (b + 1) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hbc 3
      have hd : a * b ^ 3 + 3 * a * b ^ 2 ≤ a * c ^ 3 := by
        have : a * (b + 1) ^ 3 ≤ a * c ^ 3 := Nat.mul_le_mul_left a hc1
        nlinarith
      have hdz : 3 * a * b ^ 2 ≤ z - x := by omega
      have h1 : (3 * a * b ^ 2) ^ 3 ≤ (z - x) ^ 3 := Nat.pow_le_pow_left hdz 3
      have h2 : x ^ 2 ≤ (a * b ^ 3) ^ 2 := Nat.pow_le_pow_left hxu 2
      have h3 : (a * b ^ 3) ^ 2 ≤ (3 * a * b ^ 2) ^ 3 := by
        have e1 : (a * b ^ 3) ^ 2 = a ^ 2 * b ^ 6 := by ring
        have e2 : (3 * a * b ^ 2) ^ 3 = 27 * a * (a ^ 2 * b ^ 6) := by ring
        rw [e1, e2]
        have : 1 ≤ 27 * a := by omega
        calc a ^ 2 * b ^ 6 = 1 * (a ^ 2 * b ^ 6) := by ring
          _ ≤ 27 * a * (a ^ 2 * b ^ 6) := Nat.mul_le_mul_right _ this
      omega
    · have hd : a ∣ v - u := Nat.dvd_sub hav hau
      have hpos : 0 < v - u := by omega
      have := Nat.le_of_dvd hpos hd
      omega
  choose! P hPprime hPe hPcase using hp
  have hdvd : ∀ i ∈ T, P i ^ e (P i) ∣ n + (i : ℕ) := by
    intro i hi
    rcases hPcase i hi with ⟨b, hb⟩ | ⟨_, h⟩
    · exact ⟨b ^ 3, hb⟩
    · exact h
  have hne : ∀ i ∈ T, n + (i : ℕ) ≠ 0 := by
    intro i hi h0
    have hx := (hrange i hi).1
    rw [h0] at hx
    have hx0 : x = 0 := by omega
    rw [hx0] at hgap
    simp at hgap
  have hmem : ∀ i ∈ T, P i ∈ (n + (i : ℕ)).primeFactors := by
    intro i hi
    rw [Nat.mem_primeFactors]
    refine ⟨hPprime i hi, ?_, hne i hi⟩
    exact (dvd_pow_self (P i) (hPe i hi).ne').trans (hdvd i hi)
  have hinj : Set.InjOn P (T : Set (Fin k)) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe] at hi hj
    by_contra hne'
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h => hne' (Fin.ext h)
    have ha : 0 < P i ^ e (P i) := pow_pos (hPprime i hi).pos _
    have hcaseij : (((∃ b : ℕ, n + (i : ℕ) = P i ^ e (P i) * b ^ 3) ∧
        (∃ c : ℕ, n + (j : ℕ) = P i ^ e (P i) * c ^ 3)) ∨ z - x < P i ^ e (P i)) := by
      rcases hPcase i hi with hb | ⟨hl, _⟩
      · rcases hPcase j hj with hc | ⟨hl, _⟩
        · rw [← hij] at hc
          exact Or.inl ⟨hb, hc⟩
        · rw [← hij] at hl
          exact Or.inr hl
      · exact Or.inr hl
    have hdj : P i ^ e (P i) ∣ n + (j : ℕ) := by rw [hij]; exact hdvd j hj
    rcases lt_or_gt_of_ne hval with hlt | hlt
    · exact key _ _ _ ha (hrange i hi).1 (hrange j hj).2 (by omega) (hdvd i hi) hdj hcaseij
    · refine key _ _ _ ha (hrange j hj).1 (hrange i hi).2 (by omega) hdj (hdvd i hi) ?_
      rcases hcaseij with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr h
  calc T.card = (T.image P).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (T.biUnion fun i => (n + i).primeFactors).card := by
      apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      exact Finset.mem_biUnion.mpr ⟨i, hi, hmem i hi⟩
